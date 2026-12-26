module

public import Flapjack.AltSemantics.BigSmallEquiv
public import Flapjack.AltSemantics.BigClock.Decs
import Flapjack.Misc.ProofTactics.Cases

@[expose] public section

/-!
# `bigSmallEquivScript`: big-step and small-step equivalence, declaration part

Counterpart of the declaration part of
`cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml`.
-/

namespace Flapjack.AltSemantics

open Flapjack AstHOL SemanticPrimitivesHOL NamespaceHOL
open Flapjack.Misc.Location Flapjack.Basis.Pure.MlString

private theorem falseBigEvaluateNotOfSmallEDiverges {σ : Type}
    (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
    (hdiv : smallEDiverges env (toSmallSt s) e)
    (st' : State σ) (res : Result Value Value)
    (h : BigStepEvaluate false env s e (st', res)) : False := by
  have hs := (bigExpToSmallExp (σ := σ)).1 false env s e (st', res) h rfl
  have hsmall : ∃ r' : (Store Value × HolFfiState σ) × Result Value Value,
      smallEval env (toSmallSt s) e [] r' :=
    ⟨_, by simpa [toSmallRes] using hs⟩
  exact ((untypedSafetyExp (s := toSmallSt s) env e).mp hsmall) hdiv

private theorem bigEvaluateOfSmallEvalToSmallSt {σ : Type}
    (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp)
    (r : (Store Value × HolFfiState σ) × Result Value Value)
    (h : smallEval env (toSmallSt s) e [] r) :
    ∃ (s' : State σ) (res : Result Value Value),
      r = (toSmallSt s', res) ∧ BigStepEvaluate false env s e (s', res) := by
  rcases r with ⟨stffi, res⟩
  rcases stffi with ⟨refs, ffi⟩
  let s' : State σ := { s with refs := refs, ffi := ffi }
  have h' : smallEval env (toSmallSt s) e [] (toSmallSt s', res) := by
    simpa [toSmallSt, s'] using h
  have hb := (smallBigExpEquiv env s e s' res).mp
    ⟨h', by simp [s'], by simp [s'], by simp [s'], by simp [s']⟩
  exact ⟨s', res, rfl, hb⟩

/-- HOL `e_diverges_big_clocked`
    (`bigSmallEquivScript.sml:1224-1255`).
    Proof-length note: HOL's proof is 20 lines; this port is 40 lines with
    the private helpers counted (27 own lines and 13 helper lines, about 2x),
    because Lean spells out the safety and clock-transfer steps explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "e_diverges_big_clocked" 1224]
theorem eDivergesBigClocked {σ : Type} :
    ∀ (env : SemEnv Value) (s : State σ) (e : AstHOL.Exp),
      smallEDiverges env (toSmallSt s) e ↔
        ∀ (ck : Nat), ∃ (s' : State σ),
          BigStepEvaluate true env { s with clock := ck } e
            (s', .err (.abort .timeoutError)) := by
  intro env s e
  constructor
  · intro hdiv ck
    have hnoBig : ∀ r : State σ × Result Value Value,
        ¬ BigStepEvaluate false env s e r := by
      intro r hb
      exact falseBigEvaluateNotOfSmallEDiverges env s e hdiv r.1 r.2 hb
    obtain ⟨s', hb, _⟩ :=
      (bigClockedUnclockedEquivTimeout s env e).mp hnoBig ck
    exact ⟨s', hb⟩
  · intro hall
    have hnoBig : ∀ r : State σ × Result Value Value,
        ¬ BigStepEvaluate false env s e r := by
      rw [bigClockedUnclockedEquivTimeout]
      intro c
      obtain ⟨s', hb⟩ := hall c
      have hclock := bigClockedTimeout0.1 true env { s with clock := c } e
        (s', .err (.abort .timeoutError)) hb s' ⟨rfl, rfl⟩
      exact ⟨s', hb, hclock⟩
    have hnoSmall : ∀ r : (Store Value × HolFfiState σ) × Result Value Value,
        ¬ smallEval env (toSmallSt s) e [] r := by
      intro r hsm
      obtain ⟨s', res, _, hb⟩ := bigEvaluateOfSmallEvalToSmallSt env s e r hsm
      exact hnoBig (s', res) hb
    by_contra hdiv
    obtain ⟨r, hr⟩ := (untypedSafetyExp (s := toSmallSt s) env e).mpr hdiv
    exact hnoSmall r hr

private theorem decsSafetyCons {σ : Type} (d : Dec) (ds : List Dec)
    (hd : ∀ (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec false env s d r) ↔
        ¬ BigStepDecDiverges env s d)
    (hds : ∀ (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs false env s ds r) ↔
        ¬ BigStepDecsDiverges env s ds) :
    ∀ (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs false env s (d :: ds) r) ↔
        ¬ BigStepDecsDiverges env s (d :: ds) := by
  intro s env
  constructor
  · intro hex hdiv
    rcases hex with ⟨r, hdecs⟩
    cases hdecs with
    | @consErr _ _ _ _ _ _ hdec =>
        cases hdiv with
        | @cons _ _ _ _ hdivD =>
            exact (hd s env).mp ⟨_, hdec⟩ hdivD
        | @consVal _ _ _ _ _ _ hdecVal hdivTail =>
            have heq := (decsDeterm (σ := σ)).1 false env s d
              (_, .err _) hdec (_, .val _) hdecVal
            cases heq
    | @consVal _ _ _ _ _ _ _ _ hdec htail =>
        cases hdiv with
        | @cons _ _ _ _ hdivD =>
            exact (hd s env).mp ⟨_, hdec⟩ hdivD
        | @consVal _ _ _ _ _ _ hdecVal hdivTail =>
            have heq := (decsDeterm (σ := σ)).1 false env s d
              (_, .val _) hdec (_, .val _) hdecVal
            cases heq
            exact (hds _ (extendDecEnv _ env)).mp ⟨_, htail⟩ hdivTail
  · intro hndiv
    have hndivD : ¬ BigStepDecDiverges env s d := by
      intro hdivD
      exact hndiv (BigStepDecsDiverges.cons s env d ds hdivD)
    obtain ⟨rd, hdec⟩ := (hd s env).mpr hndivD
    rcases rd with ⟨s1, res⟩
    cases res with
    | err err =>
        exact ⟨_, BigStepEvaluateDecs.consErr false s s1 env d ds
          err hdec⟩
    | val newEnv =>
        have hndivTail : ¬ BigStepDecsDiverges
            (extendDecEnv newEnv env) s1 ds := by
          intro hdivTail
          exact hndiv (BigStepDecsDiverges.consVal s s1 env d ds
            newEnv hdec hdivTail)
        obtain ⟨rt, htail⟩ :=
          (hds s1 (extendDecEnv newEnv env)).mpr hndivTail
        exact ⟨_, BigStepEvaluateDecs.consVal false s s1 _ env d ds
          newEnv _ hdec htail⟩

/-- HOL `untyped_safety_decs`
    (`bigSmallEquivScript.sml:1257-1312`).
    Proof-length note: HOL's proof is 49 lines; this port is 245 lines with
    the private declaration-safety helpers counted (190 own lines and 55
    helper lines, about 5x), because Lean spells out the mutual declaration
    induction, every constructor and both directions of the biconditional. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "untyped_safety_decs" 1257]
theorem untypedSafetyDecs {σ : Type} :
    (∀ (d : Dec) (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec false env s d r) ↔
        ¬ BigStepDecDiverges env s d) ∧
    ∀ (ds : List Dec) (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs false env s ds r) ↔
        ¬ BigStepDecsDiverges env s ds := by
  let P : Dec → Prop := fun d =>
    ∀ (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec false env s d r) ↔
        ¬ BigStepDecDiverges env s d
  let Q : List Dec → Prop := fun ds =>
    ∀ (s : State σ) (env : SemEnv Value),
      (∃ r : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs false env s ds r) ↔
        ¬ BigStepDecsDiverges env s ds
  have hP : ∀ d, P d := by
    intro d
    apply Dec.rec (motive_1 := P) (motive_2 := Q)
    · intro locs p e s env
      constructor
      · intro hex hdiv
        cases hdiv with
        | @dlet _ _ _ _ _ hdistinct hevery hsmalldiv =>
            rcases hex with ⟨r, hdec⟩
            cases hdec with
            | @dletMatch _ _ _ _ _ _ _ _ heval _ _ _ =>
                exact falseBigEvaluateNotOfSmallEDiverges env s e hsmalldiv
                  _ _ heval
            | @dletNoMatch _ _ _ _ _ _ _ heval _ _ _ =>
                exact falseBigEvaluateNotOfSmallEDiverges env s e hsmalldiv
                  _ _ heval
            | @dletTypeError _ _ _ _ _ _ _ heval _ _ _ =>
                exact falseBigEvaluateNotOfSmallEDiverges env s e hsmalldiv
                  _ _ heval
            | @dletBadBindings _ _ _ _ _ hbad =>
                exact hbad ⟨hdistinct, hevery⟩
            | @dletErr _ _ _ _ _ _ _ heval _ _ =>
                exact falseBigEvaluateNotOfSmallEDiverges env s e hsmalldiv
                  _ _ heval
      · intro hndiv
        by_cases hgood : (patBindings p).Nodup ∧
            everyExp (oneConCheck env.c) e = true
        · have hndivSmall : ¬ smallEDiverges env (toSmallSt s) e := by
            intro hdiv
            exact hndiv (BigStepDecDiverges.dlet env s locs p e
              hgood.1 hgood.2 hdiv)
          obtain ⟨r, hsmall⟩ :=
            (untypedSafetyExp (s := toSmallSt s) env e).mpr hndivSmall
          obtain ⟨s', res, _, hbig⟩ :=
            bigEvaluateOfSmallEvalToSmallSt env s e r hsmall
          cases res with
          | val v =>
              cases hm : pmatch env.c s'.refs p v [] with
              | «match» env' =>
                  exact ⟨_, BigStepEvaluateDec.dletMatch false env p e v env'
                    s s' locs hbig hgood.1 hgood.2 hm⟩
              | noMatch =>
                  exact ⟨_, BigStepEvaluateDec.dletNoMatch false env p e v
                    s s' locs hbig hgood.1 hgood.2 hm⟩
              | typeError =>
                  exact ⟨_, BigStepEvaluateDec.dletTypeError false env p e v
                    s s' locs hbig hgood.1 hgood.2 hm⟩
          | err err =>
              exact ⟨_, BigStepEvaluateDec.dletErr false env p e err
                s s' locs hbig hgood.1 hgood.2⟩
        · exact ⟨_, BigStepEvaluateDec.dletBadBindings false env p e s
            locs hgood⟩
    · intro locs funs s env
      constructor
      · intro _ hdiv
        cases hdiv
      · intro hndiv
        by_cases hgood : (funs.map Prod.fst).Nodup ∧
            funs.all (fun (_, _, e) => everyExp (oneConCheck env.c) e) = true
        · exact ⟨_, BigStepEvaluateDec.dletrecOk false env funs s locs
            hgood.1 hgood.2⟩
        · exact ⟨_, BigStepEvaluateDec.dletrecBad false env funs s locs hgood⟩
    · intro locs tds s env
      constructor
      · intro _ hdiv
        cases hdiv
      · intro hndiv
        by_cases hcheck : tds.all checkDupCtors = true
        · exact ⟨_, BigStepEvaluateDec.dtypeOk false env tds s locs hcheck⟩
        · exact ⟨_, BigStepEvaluateDec.dtypeBad false env tds s locs hcheck⟩
    · intro locs tvs tn t s env
      constructor
      · intro _ hdiv
        cases hdiv
      · intro hndiv
        exact ⟨_, BigStepEvaluateDec.dtabbrev false env tvs tn t s locs⟩
    · intro locs cn ts s env
      constructor
      · intro _ hdiv
        cases hdiv
      · intro hndiv
        exact ⟨_, BigStepEvaluateDec.dexn false env cn ts s locs⟩
    · intro mn ds ih s env
      constructor
      · intro hex hdiv
        cases hdiv with
        | @dmod _ _ _ _ hdivs =>
            rcases hex with ⟨r, hdec⟩
            cases hdec with
            | @dmodVal _ _ _ _ _ _ hdecs =>
                exact (ih s env).mp ⟨_, hdecs⟩ hdivs
            | @dmodErr _ _ _ _ _ _ hdecs =>
                exact (ih s env).mp ⟨_, hdecs⟩ hdivs
      · intro hndiv
        have hndivs : ¬ BigStepDecsDiverges env s ds := by
          intro hdivs
          exact hndiv (BigStepDecDiverges.dmod s env ds mn hdivs)
        obtain ⟨r, hdecs⟩ := (ih s env).mpr hndivs
        rcases r with ⟨s2, res⟩
        cases res with
        | val newEnv =>
            exact ⟨_, BigStepEvaluateDec.dmodVal false s s2 env ds mn
              newEnv hdecs⟩
        | err err =>
            exact ⟨_, BigStepEvaluateDec.dmodErr false s s2 env ds mn
              err hdecs⟩
    · intro lds ds ihL ihD s env
      constructor
      · intro hex hdiv
        rcases hex with ⟨r, hdec⟩
        cases hdec with
        | @dlocalOk _ _ _ _ _ _ _ hlds hds =>
            cases hdiv with
            | @dlocal _ _ _ _ hdivL =>
                exact (ihL s env).mp ⟨_, hlds⟩ hdivL
            | @dlocalOk _ _ _ _ _ _ heval hdivTail =>
                have heq := (decsDeterm (σ := σ)).2 false env s lds
                  (_, .val _) heval (_, .val _) hlds
                cases heq
                exact (ihD _ (extendDecEnv _ env)).mp ⟨_, hds⟩ hdivTail
        | @dlocalErr _ _ _ _ _ _ hlds =>
            cases hdiv with
            | @dlocal _ _ _ _ hdivL =>
                exact (ihL s env).mp ⟨_, hlds⟩ hdivL
            | @dlocalOk _ _ _ _ _ _ heval hdivTail =>
                have heq := (decsDeterm (σ := σ)).2 false env s lds
                  (_, .val _) heval (_, .err _) hlds
                cases heq
      · intro hndiv
        have hndivL : ¬ BigStepDecsDiverges env s lds := by
          intro hdivL
          exact hndiv (BigStepDecDiverges.dlocal s env lds ds hdivL)
        obtain ⟨r, hlds⟩ := (ihL s env).mpr hndivL
        rcases r with ⟨s2, res⟩
        cases res with
        | err err =>
            exact ⟨_, BigStepEvaluateDec.dlocalErr false s s2 env lds ds
              err hlds⟩
        | val newEnv =>
            have hndivD : ¬ BigStepDecsDiverges
                (extendDecEnv newEnv env) s2 ds := by
              intro hdivD
              exact hndiv (BigStepDecDiverges.dlocalOk s env lds ds s2
                newEnv hlds hdivD)
            obtain ⟨r2, hds⟩ :=
              (ihD s2 (extendDecEnv newEnv env)).mpr hndivD
            exact ⟨_, BigStepEvaluateDec.dlocalOk false s s2 env lds ds
              newEnv _ hlds hds⟩
    · intro n st env
      constructor
      · intro hex hdiv
        cases hdiv
      · intro hndiv
        cases hdecl : declareEnv st.evalState env with
        | none =>
            exact ⟨_, BigStepEvaluateDec.denvNone false env st n hdecl⟩
        | some pair =>
            rcases pair with ⟨x, es'⟩
            exact ⟨_, BigStepEvaluateDec.denvSome false env st x es' n hdecl⟩
    · intro s env
      constructor
      · intro _ hdiv
        cases hdiv
      · intro hndiv
        exact ⟨_, BigStepEvaluateDecs.nil false env s⟩
    · intro d ds ihD ihDs s env
      exact decsSafetyCons d ds ihD ihDs s env
  have hQ : ∀ ds, Q ds := by
    intro ds
    induction ds with
    | nil =>
        intro s env
        constructor
        · intro _ hdiv
          cases hdiv
        · intro hndiv
          exact ⟨_, BigStepEvaluateDecs.nil false env s⟩
    | cons d ds ih =>
        exact decsSafetyCons d ds (hP d) ih
  exact ⟨hP, hQ⟩

/-- HOL `untyped_safety_decs_alt`
    (`bigSmallEquivScript.sml:1314-1321`).
    Proof-length note: HOL's proof is 1 line; this port is 17 lines (about
    17x), because Lean states the two directions of the classical negation
    equivalence explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "untyped_safety_decs_alt" 1314]
theorem untypedSafetyDecsAlt {σ : Type} :
    (∀ (d : Dec) (s : State σ) (env : SemEnv Value),
      (∀ r : State σ × Result (SemEnv Value) Value,
        ¬ BigStepEvaluateDec false env s d r) ↔
        BigStepDecDiverges env s d) ∧
    ∀ (ds : List Dec) (s : State σ) (env : SemEnv Value),
      (∀ r : State σ × Result (SemEnv Value) Value,
        ¬ BigStepEvaluateDecs false env s ds r) ↔
        BigStepDecsDiverges env s ds := by
  constructor
  · intro d s env
    constructor
    · intro hno
      by_contra hdiv
      obtain ⟨r, hr⟩ := (untypedSafetyDecs.1 d s env).mpr hdiv
      exact hno r hr
    · intro hdiv r hr
      exact ((untypedSafetyDecs.1 d s env).mp ⟨r, hr⟩) hdiv
  · intro ds s env
    constructor
    · intro hno
      by_contra hdiv
      obtain ⟨r, hr⟩ := (untypedSafetyDecs.2 ds s env).mpr hdiv
      exact hno r hr
    · intro hdiv r hr
      exact ((untypedSafetyDecs.2 ds s env).mp ⟨r, hr⟩) hdiv

/-- HOL `dec_diverges_big_clocked`
    (`bigSmallEquivScript.sml:1323-1347`).
    Proof-length note: HOL's proof is 19 lines; this port is 32 lines (about
    1.7x), because Lean writes the total evaluation, timeout, clock-restoring
    and determinism steps explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "dec_diverges_big_clocked" 1323]
theorem decDivergesBigClocked {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (d : Dec),
      BigStepDecDiverges env st d ↔
        ∀ (ck : Nat), ∃ (st' : State σ),
          BigStepEvaluateDec true env { st with clock := ck } d
            (st', .err (.abort .timeoutError)) := by
  intro env st d
  constructor
  · intro hdiv ck
    obtain ⟨r, htot⟩ := bigClockedDecTotal env { st with clock := ck } d
    rcases r with ⟨st1, res⟩
    by_cases hres : res = .err (.abort .timeoutError)
    · exact ⟨st1, by simpa [hres] using htot⟩
    · exfalso
      have hFalse := (evaluateDecsClockedToUnclocked (σ := σ)).1 env
        { st with clock := ck } d st1 res ⟨htot, hres⟩ st.clock
      have hFalse' : BigStepEvaluateDec false env st d
          ({ st1 with clock := st.clock }, res) := by
        have hFalse2 := hFalse
        rw [withClockWithClock, withSameClock st] at hFalse2
        exact hFalse2
      have hno := (untypedSafetyDecsAlt (σ := σ)).1 d st env
      exact (hno.mpr hdiv) _ hFalse'
  · intro hall
    have hnoF : ∀ r : State σ × Result (SemEnv Value) Value,
        ¬ BigStepEvaluateDec false env st d r := by
      intro r hr
      obtain ⟨c, c', hT⟩ :=
        (evaluateDecsUnclockedToClocked (σ := σ)).1 env st d r.1 r.2 hr
      obtain ⟨st', hT'⟩ := hall c
      have heq := (decsDeterm (σ := σ)).1 true env
        { st with clock := c } d ({ r.1 with clock := c' }, r.2) hT
        (st', .err (.abort .timeoutError)) hT'
      have hres : r.2 = .err (.abort .timeoutError) :=
        congrArg Prod.snd heq
      exact ((bigDecUnclockedNoTimeout (σ := σ)).1 false env st d r hr
        (by simp)) hres
    exact ((untypedSafetyDecsAlt (σ := σ)).1 d st env).mp hnoF

/-- HOL `decs_diverges_big_clocked`
    (`bigSmallEquivScript.sml:1349-1381`).
    Proof-length note: HOL's proof is 19 lines; this port is 32 lines (about
    1.7x), because Lean writes the total evaluation, timeout, clock-restoring
    and determinism steps explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "decs_diverges_big_clocked" 1349]
theorem decsDivergesBigClocked {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec),
      BigStepDecsDiverges env st ds ↔
        ∀ (ck : Nat), ∃ (st' : State σ),
          BigStepEvaluateDecs true env { st with clock := ck } ds
            (st', .err (.abort .timeoutError)) := by
  intro env st ds
  constructor
  · intro hdiv ck
    obtain ⟨r, htot⟩ := bigClockedDecsTotal ds env { st with clock := ck }
    rcases r with ⟨st1, res⟩
    by_cases hres : res = .err (.abort .timeoutError)
    · exact ⟨st1, by simpa [hres] using htot⟩
    · exfalso
      have hFalse := (evaluateDecsClockedToUnclocked (σ := σ)).2 env
        { st with clock := ck } ds st1 res ⟨htot, hres⟩ st.clock
      have hFalse' : BigStepEvaluateDecs false env st ds
          ({ st1 with clock := st.clock }, res) := by
        have hFalse2 := hFalse
        rw [withClockWithClock, withSameClock st] at hFalse2
        exact hFalse2
      have hno := (untypedSafetyDecsAlt (σ := σ)).2 ds st env
      exact (hno.mpr hdiv) _ hFalse'
  · intro hall
    have hnoF : ∀ r : State σ × Result (SemEnv Value) Value,
        ¬ BigStepEvaluateDecs false env st ds r := by
      intro r hr
      obtain ⟨c, c', hT⟩ :=
        (evaluateDecsUnclockedToClocked (σ := σ)).2 env st ds r.1 r.2 hr
      obtain ⟨st', hT'⟩ := hall c
      have heq := (decsDeterm (σ := σ)).2 true env
        { st with clock := c } ds ({ r.1 with clock := c' }, r.2) hT
        (st', .err (.abort .timeoutError)) hT'
      have hres : r.2 = .err (.abort .timeoutError) :=
        congrArg Prod.snd heq
      exact ((bigDecUnclockedNoTimeout (σ := σ)).2 false env st ds r hr
        (by simp)) hres
    exact ((untypedSafetyDecsAlt (σ := σ)).2 ds st env).mp hnoF

private theorem stateSelfRefsFfi {σ : Type} (s : State σ) :
    ({ s with refs := s.refs, ffi := s.ffi } : State σ) = s := by
  cases s
  rfl

private theorem bigEvaluateFalseStateEq {σ : Type} (env : SemEnv Value)
    (s1 s2 : State σ) (e : AstHOL.Exp) (res : Result Value Value)
    (h : BigStepEvaluate false env s1 e (s2, res)) :
    ({ s1 with refs := s2.refs, ffi := s2.ffi } : State σ) = s2 := by
  obtain ⟨_, hclock⟩ := (bigUnclocked s1 env e s2 res 0 0).1 h
  obtain ⟨htype, hexn, hevst⟩ :=
    (evaluateNoNewTypesExns (σ := σ)).1 false env s1 e (s2, res) h
  cases s1
  cases s2
  simp_all

private theorem smallEStepRelnToDeclRtc {σ : Type} (env env' : SemEnv Value)
    (s1 s2 : State σ) (ev1 ev2 : ExpValExn) (cs1 cs2 : List SmallCtxt)
    (locs : Locs) (p : Pat)
    (h : Relation.ReflTransGen smallEStepReln
      (env, toSmallSt s1, ev1, cs1) (env', toSmallSt s2, ev2, cs2))
    (hstate : ({ s1 with refs := s2.refs, ffi := s2.ffi } : State σ) = s2) :
    Relation.ReflTransGen (smallDeclStepReln env)
      (s1, .expVal env ev1 cs1 locs p, [])
      (s2, .expVal env' ev2 cs2 locs p, []) := by
  have hdecl := eStepRelnDeclStepReln env (toSmallSt s1) ev1 cs1
    env' (toSmallSt s2) ev2 cs2 env s1 locs p [] h
  have hdecl' : Relation.ReflTransGen (smallDeclStepReln env)
      ({ s1 with refs := s1.refs, ffi := s1.ffi },
        .expVal env ev1 cs1 locs p, [])
      ({ s1 with refs := s2.refs, ffi := s2.ffi },
        .expVal env' ev2 cs2 locs p, []) := by
    simpa [toSmallSt] using hdecl
  rw [stateSelfRefsFfi s1, hstate] at hdecl'
  exact hdecl'

private theorem dletPrefixStep {σ : Type} (env : SemEnv Value) (st : State σ)
    (locs : Locs) (p : Pat) (e : AstHOL.Exp)
    (hdistinct : (patBindings p).Nodup)
    (hevery : everyExp (oneConCheck env.c) e = true) :
    smallDeclStepReln env
      (st, .decl (.dlet locs p e), [])
      (st, .expVal env (.exp e) [] locs p, []) := by
  simp [smallDeclStepReln, smallDeclStep, hdistinct, hevery, collapseEnv]

private theorem dletValPrefixRtc {σ : Type} (env : SemEnv Value)
    (s1 s2 : State σ) (e : AstHOL.Exp) (v : Value) (locs : Locs)
    (p : Pat) (hdistinct : (patBindings p).Nodup)
    (hevery : everyExp (oneConCheck env.c) e = true)
    (heval : BigStepEvaluate false env s1 e (s2, .val v)) :
    ∃ (env' : SemEnv Value),
      Relation.ReflTransGen (smallDeclStepReln env)
        (s1, .decl (.dlet locs p e), [])
        (s2, .expVal env' (.val v) [] locs p, []) := by
  have hsmall := (bigExpToSmallExp (σ := σ)).1 false env s1 e
    (s2, .val v) heval rfl
  simp only [smallEval, toSmallRes] at hsmall
  obtain ⟨env', hrtcE⟩ := hsmall
  have hstep := dletPrefixStep env s1 locs p e hdistinct hevery
  have hstate := bigEvaluateFalseStateEq env s1 s2 e (.val v) heval
  have hrtc := smallEStepRelnToDeclRtc env env' s1 s2 (.exp e) (.val v)
    [] [] locs p hrtcE hstate
  exact ⟨env', Relation.ReflTransGen.head hstep hrtc⟩

private theorem smallDeclStepExpValAbort {σ : Type} (env env' : SemEnv Value)
    (s : State σ) (ev : ExpValExn) (cs : List SmallCtxt)
    (locs : Locs) (p : Pat) (a : Abort)
    (hstep : smallEStep (env', (s.refs, s.ffi), ev, cs) = .eabort a) :
    smallDeclStep env (s, .expVal env' ev cs locs p, []) = .dabort a := by
  cases ev with
  | val v =>
      cases cs with
      | nil => simp [smallEStep, smallContinue] at hstep
      | cons frame rest => simp [smallDeclStep, hstep]
  | exn v =>
      cases cs with
      | nil => simp [smallEStep] at hstep
      | cons frame rest => simp [smallDeclStep, hstep]
  | exp e => simp [smallDeclStep, hstep]

private theorem smallEvalDecAbortOfDirect {σ : Type} (env : SemEnv Value)
    (st : State σ) (dev : DeclEval) (dcs : DeclCtxt) (a : Abort)
    (h : smallDeclStep env (st, dev, dcs) = .dabort a) :
    smallEvalDec env (st, dev, dcs) (st, .err (.abort a)) := by
  simp only [smallEvalDec]
  exact ⟨dev, dcs, Relation.ReflTransGen.refl, h⟩

private theorem smallEvalDecValOfSingle {σ : Type} (env : SemEnv Value)
    (dst : SmallDeclState σ) (st : State σ) (e : SemEnv Value)
    (h : smallDeclStepReln env dst (st, .env e, [])) :
    smallEvalDec env dst (st, .val e) := by
  simp only [smallEvalDec]
  exact Relation.ReflTransGen.single h

/-- HOL `big_dec_to_small_dec`
    (`bigSmallEquivScript.sml:1386-1506`).
    Proof-length note: HOL's proof is 110 lines; this port is 222 lines with
    the private declaration-conversion helpers counted (180 own lines and 42
    helper lines, about 2.0x), because Lean spells out each declaration
    constructor and both error cases explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "big_dec_to_small_dec" 1386]
theorem bigDecToSmallDec {σ : Type} :
    (∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (d : Dec)
        (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec ck env st d r → ¬ (ck = true) →
        smallEvalDec env (st, .decl d, []) r) ∧
    ∀ (ck : Bool) (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs ck env st ds r → ¬ (ck = true) →
        SmallEvalDecs env st ds r := by
  have hFalse1 : ∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec false env st d r →
        smallEvalDec env (st, .decl d, []) r := by
    intro env st d r h
    apply BigStepEvaluateDec.rec
      (motive_1 := fun env st d r (_ : BigStepEvaluateDec false env st d r) =>
        smallEvalDec env (st, .decl d, []) r)
      (motive_2 := fun env st ds r (_ : BigStepEvaluateDecs false env st ds r) =>
        SmallEvalDecs env st ds r)
    case dletMatch =>
      intro env p e v env' s1 s2 locs heval hdistinct hevery hmatch
      obtain ⟨envE, hprefix⟩ :=
        dletValPrefixRtc env s1 s2 e v locs p hdistinct hevery heval
      have hfinal : smallDeclStepReln env
          (s2, .expVal envE (.val v) [] locs p, [])
          (s2, .env { v := alistToNs env', c := nsEmpty }, []) := by
        simp [smallDeclStepReln, smallDeclStep, hdistinct, hmatch, collapseEnv]
      simp only [smallEvalDec]
      exact Relation.ReflTransGen.tail hprefix hfinal
    case dletNoMatch =>
      intro env p e v s1 s2 locs heval hdistinct hevery hmatch
      obtain ⟨envE, hprefix⟩ :=
        dletValPrefixRtc env s1 s2 e v locs p hdistinct hevery heval
      have hfinal : smallDeclStep env
          (s2, .expVal envE (.val v) [] locs p, []) = .draise bindExnV := by
        simp [smallDeclStep, hdistinct, hmatch, collapseEnv]
      simp only [smallEvalDec]
      exact ⟨.expVal envE (.val v) [] locs p, [], hprefix, hfinal⟩
    case dletTypeError =>
      intro env p e v s1 s2 locs heval hdistinct hevery hmatch
      obtain ⟨envE, hprefix⟩ :=
        dletValPrefixRtc env s1 s2 e v locs p hdistinct hevery heval
      have hfinal : smallDeclStep env
          (s2, .expVal envE (.val v) [] locs p, []) = .dabort .typeError := by
        simp [smallDeclStep, hdistinct, hmatch, collapseEnv]
      simp only [smallEvalDec]
      exact ⟨.expVal envE (.val v) [] locs p, [], hprefix, hfinal⟩
    case dletBadBindings =>
      intro env p e s locs hbad
      exact smallEvalDecAbortOfDirect env s (.decl (.dlet locs p e)) []
        .typeError (by simp [smallDeclStep, hbad, collapseEnv])
    case dletErr =>
      intro env p e err s s' locs heval hdistinct hevery
      cases err with
      | raise v =>
          have hsmall := (bigExpToSmallExp (σ := σ)).1 false env s e
            (s', .err (.raise v)) heval rfl
          simp only [smallEval, toSmallRes] at hsmall
          obtain ⟨envE, hrtcE⟩ := hsmall
          have hstep := dletPrefixStep env s locs p e hdistinct hevery
          have hstate := bigEvaluateFalseStateEq env s s' e (.err (.raise v))
            heval
          have hrtc := smallEStepRelnToDeclRtc env envE s s' (.exp e)
            (.exn v) [] [] locs p hrtcE hstate
          have hfinal : smallDeclStep env
              (s', .expVal envE (.exn v) [] locs p, []) = .draise v := by
            simp [smallDeclStep]
          simp only [smallEvalDec]
          exact ⟨.expVal envE (.exn v) [] locs p, [],
            Relation.ReflTransGen.head hstep hrtc, hfinal⟩
      | abort a =>
          have hsmall := (bigExpToSmallExp (σ := σ)).1 false env s e
            (s', .err (.abort a)) heval rfl
          simp only [smallEval, toSmallRes] at hsmall
          obtain ⟨envE, ev', cs', hrtcE, hstepE⟩ := hsmall
          have hstep := dletPrefixStep env s locs p e hdistinct hevery
          have hstate := bigEvaluateFalseStateEq env s s' e (.err (.abort a))
            heval
          have hrtc := smallEStepRelnToDeclRtc env envE s s' (.exp e)
            ev' [] cs' locs p hrtcE hstate
          have hfinal := smallDeclStepExpValAbort env envE s' ev' cs'
            locs p a hstepE
          simp only [smallEvalDec]
          exact ⟨.expVal envE ev' cs' locs p, [],
            Relation.ReflTransGen.head hstep hrtc, hfinal⟩
    case dletrecOk =>
      intro env funs s locs hdistinct hevery
      exact smallEvalDecValOfSingle env (s, .decl (.dletrec locs funs), [])
        s { v := buildRecEnv funs env nsEmpty, c := nsEmpty }
        (by simp [smallDeclStepReln, smallDeclStep, hdistinct, hevery,
          collapseEnv])
    case dletrecBad =>
      intro env funs s locs hbad
      have hbad' : ¬ ((funs.map Prod.fst).Nodup ∧
          (funs.all fun x =>
            everyExp (oneConCheck (collapseEnv env []).c) x.2.snd) = true) := by
        simpa only [collapseEnv] using hbad
      exact smallEvalDecAbortOfDirect env s (.decl (.dletrec locs funs)) []
        .typeError (by
          simp only [smallDeclStep]
          rw [ite_eq_right hbad'])
    case dtypeOk =>
      intro env tds s locs hcheck
      exact smallEvalDecValOfSingle env (s, .decl (.dtype locs tds), [])
        { s with nextTypeStamp := s.nextTypeStamp + tds.length }
        { v := nsEmpty, c := buildTdefs s.nextTypeStamp tds }
        (by simp [smallDeclStepReln, smallDeclStep, hcheck])
    case dtypeBad =>
      intro env tds s locs hcheck
      exact smallEvalDecAbortOfDirect env s (.decl (.dtype locs tds)) []
        .typeError (by simp [smallDeclStep, hcheck])
    case denvSome =>
      intro env st x es' n hdecl
      exact smallEvalDecValOfSingle env (st, .decl (.denv n), [])
        { st with evalState := es' }
        { v := nsSing n x, c := nsEmpty }
        (by simp [smallDeclStepReln, smallDeclStep, hdecl, collapseEnv])
    case denvNone =>
      intro env st n hdecl
      exact smallEvalDecAbortOfDirect env st (.decl (.denv n)) []
        .typeError (by simp [smallDeclStep, hdecl, collapseEnv])
    case dtabbrev =>
      intro env tvs tn t s locs
      exact smallEvalDecValOfSingle env
        (s, .decl (.dtabbrev locs tvs tn t), []) s emptyDecEnv
        (by simp [smallDeclStepReln, smallDeclStep])
    case dexn =>
      intro env cn ts s locs
      exact smallEvalDecValOfSingle env
        (s, .decl (.dexn locs cn ts), [])
        { s with nextExnStamp := s.nextExnStamp + 1 }
        { v := nsEmpty,
          c := nsSing cn (ts.length, .exnStamp s.nextExnStamp) }
        (by simp [smallDeclStepReln, smallDeclStep])
    case dmodVal =>
      intro s1 s2 env ds mn newEnv hdecs ih
      exact smallEvalDecsRvalDmod (α := σ) (β := Unit) env s1 ds ()
        s2 newEnv mn ih
    case dmodErr =>
      intro s1 s2 env ds mn err hdecs ih
      exact smallEvalDecsRerrDmod (α := σ) (β := Unit) env s1 ds ()
        s2 err mn ih
    case dlocalOk =>
      intro s1 s2 env lds ds newEnv r hlds hds ihlds ihds
      rcases r with ⟨st'', res⟩
      cases res with
      | val genv =>
          exact smallEvalDecsRvalDlocal env s1 lds s2 newEnv ds st'' genv
            ⟨ihlds, ihds⟩
      | err err =>
          exact smallEvalDecsRerrDlocal env s1 lds ds st'' err
            (Or.inr ⟨s2, newEnv, ihlds, ihds⟩)
    case dlocalErr =>
      intro s1 s2 env lds ds err hlds ih
      exact smallEvalDecsRerrDlocal env s1 lds ds s2 err (Or.inl ih)
    case nil =>
      intro env s
      exact SmallEvalDecs.nil env s
    case consErr =>
      intro s1 s2 env d ds err hdec ih
      exact SmallEvalDecs.consErr ih
    case consVal =>
      intro s1 s2 s3 env d ds newEnv r hdec hdecs ihdec ihdecs
      exact SmallEvalDecs.consVal ihdec ihdecs
    case t => exact h
  have hFalse2 : ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDecs false env st ds r → SmallEvalDecs env st ds r := by
    intro env st ds r h
    induction ds generalizing env st r with
    | nil =>
        cases h with
        | nil => exact SmallEvalDecs.nil env st
    | cons d ds ih =>
        cases h with
        | @consErr _ _ _ _ _ _ hdec =>
            exact SmallEvalDecs.consErr (hFalse1 _ _ _ _ hdec)
        | @consVal _ _ _ _ _ _ _ _ hdec hdecs =>
            exact SmallEvalDecs.consVal (hFalse1 _ _ _ _ hdec)
              (ih _ _ _ hdecs)
  constructor
  · intro ck env st d r h hnot
    cases ck with
    | true => exact absurd rfl hnot
    | false => exact hFalse1 env st d r h
  · intro ck env st ds r h hnot
    cases ck with
    | true => exact absurd rfl hnot
    | false => exact hFalse2 env st ds r h

private theorem smallDeclDivergesOfStep {σ : Type} (benv : SemEnv Value)
    (a b : SmallDeclState σ) (hstep : smallDeclStepReln benv a b)
    (hdiv : smallDeclDiverges benv b) : smallDeclDiverges benv a :=
  smallDeclDivergesPrefix benv a b ⟨Relation.ReflTransGen.single hstep, hdiv⟩

private theorem smallEvalDecOfBigFalse {σ : Type} (env : SemEnv Value)
    (st : State σ) (d : Dec)
    (r : State σ × Result (SemEnv Value) Value)
    (h : BigStepEvaluateDec false env st d r) :
    smallEvalDec env (st, .decl d, []) r :=
  bigDecToSmallDec.1 false env st d r h (by simp)

private theorem smallEvalDecsOfBigFalse {σ : Type} (env : SemEnv Value)
    (st : State σ) (ds : List Dec)
    (r : State σ × Result (SemEnv Value) Value)
    (h : BigStepEvaluateDecs false env st ds r) :
    SmallEvalDecs env st ds r :=
  bigDecToSmallDec.2 false env st ds r h (by simp)

private theorem decsDivergesCdmodStep {σ : Type} (env env' : SemEnv Value)
    (st : State σ) (d : Dec) (ds : List Dec) (mn : ModN)
    (enva envb : SemEnv Value) (cs : DeclCtxt)
    (hdiv : ∀ (env' : SemEnv Value) (cs : DeclCtxt),
      collapseEnv env' cs = env →
        smallDeclDiverges env' (st, .decl d, cs))
    (heq : extendDecEnv (extendDecEnv enva envb) (collapseEnv env' cs) = env) :
    smallDeclDiverges env'
      (st, .env enva, .cdmod mn envb (d :: ds) :: cs) := by
  have hstep : smallDeclStepReln env'
      (st, .env enva, .cdmod mn envb (d :: ds) :: cs)
      (st, .decl d, .cdmod mn (extendDecEnv enva envb) ds :: cs) := by
    simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
  have heq' : collapseEnv env'
      (.cdmod mn (extendDecEnv enva envb) ds :: cs) = env := by
    simpa [collapseEnv] using heq
  exact smallDeclDivergesOfStep env' _ _ hstep (hdiv env' _ heq')

private theorem decsDivergesCdlocalLStep {σ : Type} (env env' : SemEnv Value)
    (st : State σ) (d : Dec) (ds gds : List Dec)
    (enva envb : SemEnv Value) (cs : DeclCtxt)
    (hdiv : ∀ (env' : SemEnv Value) (cs : DeclCtxt),
      collapseEnv env' cs = env →
        smallDeclDiverges env' (st, .decl d, cs))
    (heq : extendDecEnv (extendDecEnv enva envb) (collapseEnv env' cs) = env) :
    smallDeclDiverges env'
      (st, .env enva, .cdlocalL envb (d :: ds) gds :: cs) := by
  have hstep : smallDeclStepReln env'
      (st, .env enva, .cdlocalL envb (d :: ds) gds :: cs)
      (st, .decl d, .cdlocalL (extendDecEnv enva envb) ds gds :: cs) := by
    simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
  have heq' : collapseEnv env'
      (.cdlocalL (extendDecEnv enva envb) ds gds :: cs) = env := by
    simpa [collapseEnv] using heq
  exact smallDeclDivergesOfStep env' _ _ hstep (hdiv env' _ heq')

private theorem decsDivergesCdlocalGStep {σ : Type} (env env' : SemEnv Value)
    (st : State σ) (d : Dec) (ds : List Dec)
    (enva lenv genv : SemEnv Value) (cs : DeclCtxt)
    (hdiv : ∀ (env' : SemEnv Value) (cs : DeclCtxt),
      collapseEnv env' cs = env →
        smallDeclDiverges env' (st, .decl d, cs))
    (heq : extendDecEnv (extendDecEnv (extendDecEnv enva genv) lenv)
      (collapseEnv env' cs) = env) :
    smallDeclDiverges env'
      (st, .env enva, .cdlocalG lenv genv (d :: ds) :: cs) := by
  have hstep : smallDeclStepReln env'
      (st, .env enva, .cdlocalG lenv genv (d :: ds) :: cs)
      (st, .decl d, .cdlocalG lenv (extendDecEnv enva genv) ds :: cs) := by
    simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
  have heq' : collapseEnv env'
      (.cdlocalG lenv (extendDecEnv enva genv) ds :: cs) = env := by
    simpa [collapseEnv] using heq
  exact smallDeclDivergesOfStep env' _ _ hstep (hdiv env' _ heq')

/-- HOL `dec_diverges_imp_small_decl_diverges`
    (`bigSmallEquivScript.sml:1507-1595`).
    Proof-length note: HOL's proof is 72 lines; this port is 378 lines with
    the private conversion helpers counted (351 own lines and 27 helper
    lines, about 5.2x), because Lean writes each declaration-context frame
    and the context weakening step explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "dec_diverges_imp_small_decl_diverges" 1507]
theorem decDivergesImpSmallDeclDiverges {σ : Type} :
    (∀ (env : SemEnv Value) (st : State σ) (d : Dec),
      BigStepDecDiverges env st d →
        ∀ (env' : SemEnv Value) (cs : DeclCtxt),
          collapseEnv env' cs = env →
            smallDeclDiverges env' (st, .decl d, cs)) ∧
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec),
      BigStepDecsDiverges env st ds →
        (∀ (env' : SemEnv Value) (cs : DeclCtxt) (enva envb : SemEnv Value)
            (mn : ModN),
          extendDecEnv (extendDecEnv enva envb) (collapseEnv env' cs) = env →
            smallDeclDiverges env'
              (st, .env enva, .cdmod mn envb ds :: cs)) ∧
        (∀ (env' : SemEnv Value) (cs : DeclCtxt) (enva envb : SemEnv Value)
            (gds : List Dec),
          extendDecEnv (extendDecEnv enva envb) (collapseEnv env' cs) = env →
            smallDeclDiverges env'
              (st, .env enva, .cdlocalL envb ds gds :: cs)) ∧
        ∀ (env' : SemEnv Value) (cs : DeclCtxt) (enva lenv genv : SemEnv Value),
          extendDecEnv (extendDecEnv (extendDecEnv enva genv) lenv)
              (collapseEnv env' cs) = env →
            smallDeclDiverges env'
              (st, .env enva, .cdlocalG lenv genv ds :: cs) := by
  let P : (env : SemEnv Value) → (st : State σ) → (d : Dec) →
      BigStepDecDiverges env st d → Prop := fun env st d _ =>
    ∀ (env' : SemEnv Value) (cs : DeclCtxt),
      collapseEnv env' cs = env →
        smallDeclDiverges env' (st, .decl d, cs)
  let Q : (env : SemEnv Value) → (st : State σ) → (ds : List Dec) →
      BigStepDecsDiverges env st ds → Prop := fun env st ds _ =>
    (∀ (env' : SemEnv Value) (cs : DeclCtxt) (enva envb : SemEnv Value)
        (mn : ModN),
      extendDecEnv (extendDecEnv enva envb) (collapseEnv env' cs) = env →
        smallDeclDiverges env'
          (st, .env enva, .cdmod mn envb ds :: cs)) ∧
    (∀ (env' : SemEnv Value) (cs : DeclCtxt) (enva envb : SemEnv Value)
        (gds : List Dec),
      extendDecEnv (extendDecEnv enva envb) (collapseEnv env' cs) = env →
        smallDeclDiverges env'
          (st, .env enva, .cdlocalL envb ds gds :: cs)) ∧
    ∀ (env' : SemEnv Value) (cs : DeclCtxt) (enva lenv genv : SemEnv Value),
      extendDecEnv (extendDecEnv (extendDecEnv enva genv) lenv)
          (collapseEnv env' cs) = env →
        smallDeclDiverges env'
          (st, .env enva, .cdlocalG lenv genv ds :: cs)
  have hP : ∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (h : BigStepDecDiverges env st d), P env st d h := by
    intro env st d h
    apply BigStepDecDiverges.rec (motive_1 := P) (motive_2 := Q)
    case dlet =>
      intro env st locs p e hdistinct hevery hdiv env' cs heq
      have hstep : smallDeclStepReln env'
          (st, .decl (.dlet locs p e), cs)
          (st, .expVal (collapseEnv env' cs) (.exp e) [] locs p, cs) := by
        simp [smallDeclStepReln, smallDeclStep, heq, hdistinct, hevery]
      have hdiv' : smallEDiverges (collapseEnv env' cs) (st.refs, st.ffi) e := by
        simpa [heq] using hdiv
      have hb : smallDeclDiverges env'
          (st, .expVal (collapseEnv env' cs) (.exp e) [] locs p, cs) :=
        smallDeclDivergesExpVal (α := Unit) (β := Unit) () st ()
          env' (collapseEnv env' cs) e locs p cs hdiv'
      exact smallDeclDivergesOfStep env' _ _ hstep hb
    case dmod =>
      intro st env ds mn hdivs ih env' cs heq
      have hstep : smallDeclStepReln env'
          (st, .decl (.dmod mn ds), cs)
          (st, .env emptyDecEnv, .cdmod mn emptyDecEnv ds :: cs) := by
        simp [smallDeclStepReln, smallDeclStep]
      have heq' : extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
          (collapseEnv env' cs) = env := by
        simpa [extendDecEnvEmptyDecEnv] using heq
      have hdivB := ih.1 env' cs emptyDecEnv emptyDecEnv mn heq'
      exact smallDeclDivergesOfStep env' _ _ hstep hdivB
    case dlocalOk =>
      intro st env lds ds st2 newEnv heval hdiv ih env' cs heq
      have hstep : smallDeclStepReln env'
          (st, .decl (.dlocal lds ds), cs)
          (st, .env emptyDecEnv, .cdlocalL emptyDecEnv lds ds :: cs) := by
        simp [smallDeclStepReln, smallDeclStep]
      have hs := smallEvalDecsOfBigFalse env st lds (st2, .val newEnv) heval
      have henv : env = extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
          (collapseEnv env' cs) := by
        simpa [extendDecEnvEmptyDecEnv] using heq.symm
      have hrtc0 := smallEvalDecsRvalDlocalLemma1 env st lds st2 newEnv
        emptyDecEnv emptyDecEnv (collapseEnv env' cs) ds ⟨hs, henv⟩
      have hrtc := rtcDeclStepRelnCtxtWeaken env' cs st (.env emptyDecEnv)
        [.cdlocalL emptyDecEnv lds ds] st2 (.env emptyDecEnv)
        [.cdlocalG (extendDecEnv (extendDecEnv newEnv emptyDecEnv)
          emptyDecEnv) emptyDecEnv ds] hrtc0
      have hrtc' : Relation.ReflTransGen (smallDeclStepReln env')
          (st, .env emptyDecEnv, .cdlocalL emptyDecEnv lds ds :: cs)
          (st2, .env emptyDecEnv,
            .cdlocalG newEnv emptyDecEnv ds :: cs) := by
        simpa [extendDecEnvEmptyDecEnv] using hrtc
      have henvTail : extendDecEnv
          (extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv) newEnv)
          (collapseEnv env' cs) = extendDecEnv newEnv env := by
        have h1 : extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
            newEnv = newEnv := by
          simp [extendDecEnvEmptyDecEnv]
        rw [h1, heq]
      have hdivEnd := ih.2.2 env' cs emptyDecEnv newEnv emptyDecEnv henvTail
      have hdivB := smallDeclDivergesPrefix env' _ _ ⟨hrtc', hdivEnd⟩
      exact smallDeclDivergesOfStep env' _ _ hstep hdivB
    case dlocal =>
      intro st env lds ds hdivL ih env' cs heq
      have hstep : smallDeclStepReln env'
          (st, .decl (.dlocal lds ds), cs)
          (st, .env emptyDecEnv, .cdlocalL emptyDecEnv lds ds :: cs) := by
        simp [smallDeclStepReln, smallDeclStep]
      have heq' : extendDecEnv (extendDecEnv emptyDecEnv emptyDecEnv)
          (collapseEnv env' cs) = env := by
        simpa [extendDecEnvEmptyDecEnv] using heq
      have hdivB := ih.2.1 env' cs emptyDecEnv emptyDecEnv ds heq'
      exact smallDeclDivergesOfStep env' _ _ hstep hdivB
    case cons =>
      intro st env d ds hdiv ih
      constructor
      · intro env' cs enva envb mn heq
        exact decsDivergesCdmodStep env env' st d ds mn enva envb cs
          (fun env' cs heq => ih env' cs heq) heq
      · constructor
        · intro env' cs enva envb gds heq
          exact decsDivergesCdlocalLStep env env' st d ds gds enva envb cs
            (fun env' cs heq => ih env' cs heq) heq
        · intro env' cs enva lenv genv heq
          exact decsDivergesCdlocalGStep env env' st d ds enva lenv genv cs
            (fun env' cs heq => ih env' cs heq) heq
    case consVal =>
      intro s1 s2 env d ds newEnv heval hdiv ih
      constructor
      · intro env' cs enva envb mn heq
        have hstep : smallDeclStepReln env'
            (s1, .env enva, .cdmod mn envb (d :: ds) :: cs)
            (s1, .decl d, .cdmod mn (extendDecEnv enva envb) ds :: cs) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
        have hs := smallEvalDecOfBigFalse env s1 d (s2, .val newEnv) heval
        have hrtcSmall : Relation.ReflTransGen (smallDeclStepReln env)
            (s1, .decl d, []) (s2, .env newEnv, []) := by
          simpa [smallEvalDec] using hs
        let extra : DeclCtxt :=
          .cdmod mn (extendDecEnv enva envb) ds :: cs
        have henv : env = collapseEnv env' extra := by
          simp [extra, collapseEnv]
          exact heq.symm
        have hrtcBase : Relation.ReflTransGen
            (smallDeclStepReln (collapseEnv env' extra))
            (s1, .decl d, []) (s2, .env newEnv, []) := by
          simpa [henv] using hrtcSmall
        have hrtc := rtcDeclStepRelnCtxtWeaken env' extra s1 (.decl d) []
          s2 (.env newEnv) [] hrtcBase
        have hrtcC : Relation.ReflTransGen (smallDeclStepReln env')
            (s1, .decl d, .cdmod mn (extendDecEnv enva envb) ds :: cs)
            (s2, .env newEnv,
              .cdmod mn (extendDecEnv enva envb) ds :: cs) := by
          simpa [extra] using hrtc
        have heqTail : extendDecEnv
            (extendDecEnv newEnv (extendDecEnv enva envb))
            (collapseEnv env' cs) = extendDecEnv newEnv env := by
          rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc, heq]
        have hdivD := ih.1 env' cs newEnv (extendDecEnv enva envb) mn heqTail
        have hrtcB := Relation.ReflTransGen.head hstep hrtcC
        exact smallDeclDivergesPrefix env' _ _ ⟨hrtcB, hdivD⟩
      · constructor
        · intro env' cs enva envb gds heq
          have hstep : smallDeclStepReln env'
              (s1, .env enva, .cdlocalL envb (d :: ds) gds :: cs)
              (s1, .decl d,
                .cdlocalL (extendDecEnv enva envb) ds gds :: cs) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
          have hs := smallEvalDecOfBigFalse env s1 d (s2, .val newEnv) heval
          have hrtcSmall : Relation.ReflTransGen (smallDeclStepReln env)
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [smallEvalDec] using hs
          let extra : DeclCtxt :=
            .cdlocalL (extendDecEnv enva envb) ds gds :: cs
          have henv : env = collapseEnv env' extra := by
            simp [extra, collapseEnv]
            exact heq.symm
          have hrtcBase : Relation.ReflTransGen
              (smallDeclStepReln (collapseEnv env' extra))
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [henv] using hrtcSmall
          have hrtc := rtcDeclStepRelnCtxtWeaken env' extra s1 (.decl d) []
            s2 (.env newEnv) [] hrtcBase
          have hrtcC : Relation.ReflTransGen (smallDeclStepReln env')
              (s1, .decl d,
                .cdlocalL (extendDecEnv enva envb) ds gds :: cs)
              (s2, .env newEnv,
                .cdlocalL (extendDecEnv enva envb) ds gds :: cs) := by
            simpa [extra] using hrtc
          have heqTail : extendDecEnv
              (extendDecEnv newEnv (extendDecEnv enva envb))
              (collapseEnv env' cs) = extendDecEnv newEnv env := by
            rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc, heq]
          have hdivD := ih.2.1 env' cs newEnv
            (extendDecEnv enva envb) gds heqTail
          have hrtcB := Relation.ReflTransGen.head hstep hrtcC
          exact smallDeclDivergesPrefix env' _ _ ⟨hrtcB, hdivD⟩
        · intro env' cs enva lenv genv heq
          have hstep : smallDeclStepReln env'
              (s1, .env enva, .cdlocalG lenv genv (d :: ds) :: cs)
              (s1, .decl d,
                .cdlocalG lenv (extendDecEnv enva genv) ds :: cs) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
          have hs := smallEvalDecOfBigFalse env s1 d (s2, .val newEnv) heval
          have hrtcSmall : Relation.ReflTransGen (smallDeclStepReln env)
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [smallEvalDec] using hs
          let extra : DeclCtxt :=
            .cdlocalG lenv (extendDecEnv enva genv) ds :: cs
          have henv : env = collapseEnv env' extra := by
            simp [extra, collapseEnv]
            exact heq.symm
          have hrtcBase : Relation.ReflTransGen
              (smallDeclStepReln (collapseEnv env' extra))
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [henv] using hrtcSmall
          have hrtc := rtcDeclStepRelnCtxtWeaken env' extra s1 (.decl d) []
            s2 (.env newEnv) [] hrtcBase
          have hrtcC : Relation.ReflTransGen (smallDeclStepReln env')
              (s1, .decl d,
                .cdlocalG lenv (extendDecEnv enva genv) ds :: cs)
              (s2, .env newEnv,
                .cdlocalG lenv (extendDecEnv enva genv) ds :: cs) := by
            simpa [extra] using hrtc
          have heqTail : extendDecEnv
              (extendDecEnv (extendDecEnv newEnv (extendDecEnv enva genv))
                lenv) (collapseEnv env' cs) = extendDecEnv newEnv env := by
            rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
              newEnv (extendDecEnv enva genv) lenv]
            rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
              newEnv (extendDecEnv (extendDecEnv enva genv) lenv)
              (collapseEnv env' cs)]
            rw [heq]
          have hdivD := ih.2.2 env' cs newEnv lenv
            (extendDecEnv enva genv) heqTail
          have hrtcB := Relation.ReflTransGen.head hstep hrtcC
          exact smallDeclDivergesPrefix env' _ _ ⟨hrtcB, hdivD⟩
    case t => exact h
  have hQ : ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec)
      (h : BigStepDecsDiverges env st ds), Q env st ds h := by
    intro env st ds h
    apply BigStepDecsDiverges.rec (motive_1 := fun _ _ _ _ => True)
      (motive_2 := Q)
    all_goals
      try
        intros
        trivial
    case cons =>
      intro st env d ds hdiv ih
      constructor
      · intro env' cs enva envb mn heq
        exact decsDivergesCdmodStep env env' st d ds mn enva envb cs
          (fun env' cs heq => hP env st d hdiv env' cs heq) heq
      · constructor
        · intro env' cs enva envb gds heq
          exact decsDivergesCdlocalLStep env env' st d ds gds enva envb cs
            (fun env' cs heq => hP env st d hdiv env' cs heq) heq
        · intro env' cs enva lenv genv heq
          exact decsDivergesCdlocalGStep env env' st d ds enva lenv genv cs
            (fun env' cs heq => hP env st d hdiv env' cs heq) heq
    case consVal =>
      intro s1 s2 env d ds newEnv heval hdiv ih
      constructor
      · intro env' cs enva envb mn heq
        have hstep : smallDeclStepReln env'
            (s1, .env enva, .cdmod mn envb (d :: ds) :: cs)
            (s1, .decl d, .cdmod mn (extendDecEnv enva envb) ds :: cs) := by
          simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
        have hs := smallEvalDecOfBigFalse env s1 d (s2, .val newEnv) heval
        have hrtcSmall : Relation.ReflTransGen (smallDeclStepReln env)
            (s1, .decl d, []) (s2, .env newEnv, []) := by
          simpa [smallEvalDec] using hs
        let extra : DeclCtxt :=
          .cdmod mn (extendDecEnv enva envb) ds :: cs
        have henv : env = collapseEnv env' extra := by
          simp [extra, collapseEnv]
          exact heq.symm
        have hrtcBase : Relation.ReflTransGen
            (smallDeclStepReln (collapseEnv env' extra))
            (s1, .decl d, []) (s2, .env newEnv, []) := by
          simpa [henv] using hrtcSmall
        have hrtc := rtcDeclStepRelnCtxtWeaken env' extra s1 (.decl d) []
          s2 (.env newEnv) [] hrtcBase
        have hrtcC : Relation.ReflTransGen (smallDeclStepReln env')
            (s1, .decl d, .cdmod mn (extendDecEnv enva envb) ds :: cs)
            (s2, .env newEnv,
              .cdmod mn (extendDecEnv enva envb) ds :: cs) := by
          simpa [extra] using hrtc
        have heqTail : extendDecEnv
            (extendDecEnv newEnv (extendDecEnv enva envb))
            (collapseEnv env' cs) = extendDecEnv newEnv env := by
          rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc, heq]
        have hdivD := ih.1 env' cs newEnv (extendDecEnv enva envb) mn heqTail
        have hrtcB := Relation.ReflTransGen.head hstep hrtcC
        exact smallDeclDivergesPrefix env' _ _ ⟨hrtcB, hdivD⟩
      · constructor
        · intro env' cs enva envb gds heq
          have hstep : smallDeclStepReln env'
              (s1, .env enva, .cdlocalL envb (d :: ds) gds :: cs)
              (s1, .decl d,
                .cdlocalL (extendDecEnv enva envb) ds gds :: cs) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
          have hs := smallEvalDecOfBigFalse env s1 d (s2, .val newEnv) heval
          have hrtcSmall : Relation.ReflTransGen (smallDeclStepReln env)
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [smallEvalDec] using hs
          let extra : DeclCtxt :=
            .cdlocalL (extendDecEnv enva envb) ds gds :: cs
          have henv : env = collapseEnv env' extra := by
            simp [extra, collapseEnv]
            exact heq.symm
          have hrtcBase : Relation.ReflTransGen
              (smallDeclStepReln (collapseEnv env' extra))
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [henv] using hrtcSmall
          have hrtc := rtcDeclStepRelnCtxtWeaken env' extra s1 (.decl d) []
            s2 (.env newEnv) [] hrtcBase
          have hrtcC : Relation.ReflTransGen (smallDeclStepReln env')
              (s1, .decl d,
                .cdlocalL (extendDecEnv enva envb) ds gds :: cs)
              (s2, .env newEnv,
                .cdlocalL (extendDecEnv enva envb) ds gds :: cs) := by
            simpa [extra] using hrtc
          have heqTail : extendDecEnv
              (extendDecEnv newEnv (extendDecEnv enva envb))
              (collapseEnv env' cs) = extendDecEnv newEnv env := by
            rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc, heq]
          have hdivD := ih.2.1 env' cs newEnv
            (extendDecEnv enva envb) gds heqTail
          have hrtcB := Relation.ReflTransGen.head hstep hrtcC
          exact smallDeclDivergesPrefix env' _ _ ⟨hrtcB, hdivD⟩
        · intro env' cs enva lenv genv heq
          have hstep : smallDeclStepReln env'
              (s1, .env enva, .cdlocalG lenv genv (d :: ds) :: cs)
              (s1, .decl d,
                .cdlocalG lenv (extendDecEnv enva genv) ds :: cs) := by
            simp [smallDeclStepReln, smallDeclStep, smallDeclContinue]
          have hs := smallEvalDecOfBigFalse env s1 d (s2, .val newEnv) heval
          have hrtcSmall : Relation.ReflTransGen (smallDeclStepReln env)
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [smallEvalDec] using hs
          let extra : DeclCtxt :=
            .cdlocalG lenv (extendDecEnv enva genv) ds :: cs
          have henv : env = collapseEnv env' extra := by
            simp [extra, collapseEnv]
            exact heq.symm
          have hrtcBase : Relation.ReflTransGen
              (smallDeclStepReln (collapseEnv env' extra))
              (s1, .decl d, []) (s2, .env newEnv, []) := by
            simpa [henv] using hrtcSmall
          have hrtc := rtcDeclStepRelnCtxtWeaken env' extra s1 (.decl d) []
            s2 (.env newEnv) [] hrtcBase
          have hrtcC : Relation.ReflTransGen (smallDeclStepReln env')
              (s1, .decl d,
                .cdlocalG lenv (extendDecEnv enva genv) ds :: cs)
              (s2, .env newEnv,
                .cdlocalG lenv (extendDecEnv enva genv) ds :: cs) := by
            simpa [extra] using hrtc
          have heqTail : extendDecEnv
              (extendDecEnv (extendDecEnv newEnv (extendDecEnv enva genv))
                lenv) (collapseEnv env' cs) = extendDecEnv newEnv env := by
            rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
              newEnv (extendDecEnv enva genv) lenv]
            rw [← Flapjack.SemanticPrimitivesProps.extendDecEnv_assoc
              newEnv (extendDecEnv (extendDecEnv enva genv) lenv)
              (collapseEnv env' cs)]
            rw [heq]
          have hdivD := ih.2.2 env' cs newEnv lenv
            (extendDecEnv enva genv) heqTail
          have hrtcB := Relation.ReflTransGen.head hstep hrtcC
          exact smallDeclDivergesPrefix env' _ _ ⟨hrtcB, hdivD⟩
  exact ⟨hP, hQ⟩

private theorem smallEvalDecDlocalNilOfSmallEvalDecs {σ : Type}
    (env : SemEnv Value) (st : State σ) (ds : List Dec)
    (st' : State σ) (res : Result (SemEnv Value) Value)
    (h : SmallEvalDecs env st ds (st', res)) :
    smallEvalDec env (st, .decl (.dlocal [] ds), []) (st', res) := by
  cases res with
  | val genv =>
      have h' : SmallEvalDecs (extendDecEnv emptyDecEnv env) st ds
          (st', .val genv) := by
        simpa [extendDecEnvEmptyDecEnv] using h
      exact smallEvalDecsRvalDlocal env st [] st emptyDecEnv ds st' genv
        ⟨SmallEvalDecs.nil env st, h'⟩
  | err err =>
      have h' : SmallEvalDecs (extendDecEnv emptyDecEnv env) st ds
          (st', .err err) := by
        simpa [extendDecEnvEmptyDecEnv] using h
      exact smallEvalDecsRerrDlocal env st [] ds st' err
        (Or.inr ⟨st, emptyDecEnv, SmallEvalDecs.nil env st, h'⟩)

private theorem smallDeclDivergesDlocalNilOfDecsDiverges {σ : Type}
    (env : SemEnv Value) (st : State σ) (ds : List Dec)
    (hdiv : BigStepDecsDiverges env st ds) :
    smallDeclDiverges env (st, .decl (.dlocal [] ds), []) := by
  have hQ := (decDivergesImpSmallDeclDiverges (σ := σ)).2 env st ds hdiv
  have hdivG := hQ.2.2 env [] emptyDecEnv emptyDecEnv emptyDecEnv
    (by simp [extendDecEnvEmptyDecEnv, collapseEnv])
  have hstep1 : smallDeclStepReln env
      (st, .decl (.dlocal [] ds), [])
      (st, .env emptyDecEnv, .cdlocalL emptyDecEnv [] ds :: []) := by
    simp [smallDeclStepReln, smallDeclStep]
  have hstep2 : smallDeclStepReln env
      (st, .env emptyDecEnv, .cdlocalL emptyDecEnv [] ds :: [])
      (st, .env emptyDecEnv,
        .cdlocalG emptyDecEnv emptyDecEnv ds :: []) := by
    simp [smallDeclStepReln, smallDeclStep, smallDeclContinue,
      extendDecEnvEmptyDecEnv]
  exact smallDeclDivergesPrefix env _ _ ⟨
    Relation.ReflTransGen.head hstep1 (Relation.ReflTransGen.single hstep2),
    hdivG⟩

/-- HOL `small_big_dec_equiv`
    (`bigSmallEquivScript.sml:1597-1616`).
    Proof-length note: HOL's proof is 15 lines; this port is 25 lines with
    the shared private helper counted (24 own lines and 1 helper line, about
    1.7x), because Lean states the existence split, determinism comparison
    and total contradiction explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_big_dec_equiv" 1597]
theorem smallBigDecEquiv {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (d : Dec)
      (r : State σ × Result (SemEnv Value) Value),
      BigStepEvaluateDec false env st d r ↔
        smallEvalDec env (st, .decl d, []) r := by
  intro env st d r
  constructor
  · intro h
    exact smallEvalDecOfBigFalse env st d r h
  · intro hsmall
    by_cases hex : ∃ res : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDec false env st d res
    · obtain ⟨res, hres⟩ := hex
      have hsres := smallEvalDecOfBigFalse env st d res hres
      have heq := smallEvalDecDeterm env (st, .decl d, []) r res
        ⟨hsmall, hsres⟩
      rw [heq]
      exact hres
    · exfalso
      have hno : ∀ res : State σ × Result (SemEnv Value) Value,
          ¬ BigStepEvaluateDec false env st d res := by
        intro res hres
        exact hex ⟨res, hres⟩
      have hdiv := ((untypedSafetyDecsAlt (σ := σ)).1 d st env).mp hno
      have hsmallDiv :=
        (decDivergesImpSmallDeclDiverges (σ := σ)).1 env st d hdiv env []
          rfl
      exact ((smallDeclTotal (α := σ) env
        (st, .decl d, [])).mpr hsmallDiv) r hsmall

/-- HOL `small_big_decs_equiv`
    (`bigSmallEquivScript.sml:1618-1654`).
    HOL leaves `ds` free; Lean binds it after the explicit quantifiers in
    first-occurrence order. The vacuous `d` keeps its independent type.
    Proof-length note: HOL's proof is 32 lines; this port is 54 lines with
    the private declaration helpers counted (24 own lines and 30 helper
    lines, about 1.7x), because Lean writes the determinism split, divergence
    contradiction and local-declaration conversion explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_big_decs_equiv" 1618]
theorem smallBigDecsEquiv {σ α : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (_d : α)
      (r : State σ × Result (SemEnv Value) Value) (ds : List Dec),
      BigStepEvaluateDecs false env st ds r ↔
        SmallEvalDecs env st ds r := by
  intro env st _d r ds
  constructor
  · intro h
    exact smallEvalDecsOfBigFalse env st ds r h
  · intro hsmall
    by_cases hex : ∃ res : State σ × Result (SemEnv Value) Value,
        BigStepEvaluateDecs false env st ds res
    · obtain ⟨res, hres⟩ := hex
      have hsres := smallEvalDecsOfBigFalse env st ds res hres
      have heq := smallEvalDecsDeterm env st ds r res ⟨hsmall, hsres⟩
      rw [heq]
      exact hres
    · exfalso
      have hno : ∀ res : State σ × Result (SemEnv Value) Value,
          ¬ BigStepEvaluateDecs false env st ds res := by
        intro res hres
        exact hex ⟨res, hres⟩
      have hdiv := ((untypedSafetyDecsAlt (σ := σ)).2 ds st env).mp hno
      have hsmallDiv :=
        smallDeclDivergesDlocalNilOfDecsDiverges env st ds hdiv
      have hlocal := smallEvalDecDlocalNilOfSmallEvalDecs env st ds
        r.1 r.2 hsmall
      exact ((smallDeclTotal (α := σ) env
        (st, .decl (.dlocal [] ds), [])).mpr hsmallDiv) r hlocal

/-- HOL `small_big_dec_equiv_diverge`
    (`bigSmallEquivScript.sml:1656-1668`).
    Proof-length note: HOL's proof is 8 lines; this port is 13 lines with the
    shared private helper counted (12 own lines and 1 helper line, about
    1.6x), because Lean spells out the divergence implication and the total
    contradiction explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_big_dec_equiv_diverge" 1656]
theorem smallBigDecEquivDiverge {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (d : Dec),
      BigStepDecDiverges env st d ↔
        smallDeclDiverges env (st, .decl d, []) := by
  intro env st d
  constructor
  · intro hdiv
    exact (decDivergesImpSmallDeclDiverges (σ := σ)).1 env st d hdiv
      env [] rfl
  · intro hsmallDiv
    by_contra hndiv
    obtain ⟨r, hbig⟩ :=
      ((untypedSafetyDecs (σ := σ)).1 d st env).mpr hndiv
    have hsmall := smallEvalDecOfBigFalse env st d r hbig
    exact ((smallDeclTotal (α := σ) env
      (st, .decl d, [])).mpr hsmallDiv) r hsmall

/-- HOL `small_big_decs_equiv_diverge`
    (`bigSmallEquivScript.sml:1670-1704`).
    Proof-length note: HOL's proof is 24 lines; this port is 43 lines with
    the private declaration helpers counted (13 own lines and 30 helper
    lines, about 1.8x), because Lean states the two-step reduction and the
    total contradiction explicitly. -/
@[hol "cakeml/semantics/alt_semantics/proofs/bigSmallEquivScript.sml"
  "small_big_decs_equiv_diverge" 1670]
theorem smallBigDecsEquivDiverge {σ : Type} :
    ∀ (env : SemEnv Value) (st : State σ) (ds : List Dec),
      BigStepDecsDiverges env st ds ↔
        smallDeclDiverges env (st, .decl (.dlocal [] ds), []) := by
  intro env st ds
  constructor
  · intro hdiv
    exact smallDeclDivergesDlocalNilOfDecsDiverges env st ds hdiv
  · intro hsmallDiv
    by_contra hndiv
    obtain ⟨r, hbig⟩ :=
      ((untypedSafetyDecs (σ := σ)).2 ds st env).mpr hndiv
    have hsmall := smallEvalDecsOfBigFalse env st ds r hbig
    have hlocal := smallEvalDecDlocalNilOfSmallEvalDecs env st ds
      r.1 r.2 hsmall
    exact ((smallDeclTotal (α := σ) env
      (st, .decl (.dlocal [] ds), [])).mpr hsmallDiv) r hlocal

end Flapjack.AltSemantics
