module

public import Flapjack.EvaluateProps.ClockRestart
public import Flapjack.EvaluateProps.ClockIoConsequences
public import Flapjack.EvaluateHOL.Induction
public import Flapjack.EvaluateHOL.ClockFull

@[expose] public section

/-! The next type and exception stamps of the starting state determine the
corresponding stamps of the final state: restamping the starting state and
re-running the evaluation restamps the final state identically. Evaluation
inherits the rational-cut assumption (SOUNDNESS item 8). -/
namespace Flapjack.EvaluateProps
open Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.AstHOL Flapjack.EvaluateHOL

/-- Flapjack induction infrastructure: the expression conjunct of the
stamp-setting theorem. -/
def StampExpsAt {σ : Type} (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp) : Prop :=
  ∀ (s1 : State σ) (res : Result (List Value) Value), evaluate s env es = (s1, res) →
    (s1.nextTypeStamp = s.nextTypeStamp →
      ∀ k, evaluate { s with nextTypeStamp := k } env es =
        ({ s1 with nextTypeStamp := k }, res)) ∧
    (s1.nextExnStamp = s.nextExnStamp →
      ∀ k, evaluate { s with nextExnStamp := k } env es =
        ({ s1 with nextExnStamp := k }, res))

/-- Flapjack induction infrastructure: the pattern-match conjunct. -/
def StampMatchAt {σ : Type} (s : State σ) (env : SemEnv Value) (value : Value)
    (clauses : List (Pat × AstHOL.Exp)) (err : Value) : Prop :=
  ∀ (s1 : State σ) (res : Result (List Value) Value),
    evaluateMatch s env value clauses err = (s1, res) →
    (s1.nextTypeStamp = s.nextTypeStamp →
      ∀ k, evaluateMatch { s with nextTypeStamp := k } env value clauses err =
        ({ s1 with nextTypeStamp := k }, res)) ∧
    (s1.nextExnStamp = s.nextExnStamp →
      ∀ k, evaluateMatch { s with nextExnStamp := k } env value clauses err =
        ({ s1 with nextExnStamp := k }, res))

/-- Flapjack induction infrastructure: the declaration conjunct. -/
def StampDecsAt {σ : Type} (s : State σ) (env : SemEnv Value) (ds : List Dec) : Prop :=
  ∀ (s1 : State σ) (res : Result (SemEnv Value) Value), evaluateDecs s env ds = (s1, res) →
    (s1.nextTypeStamp = s.nextTypeStamp →
      ∀ k, evaluateDecs { s with nextTypeStamp := k } env ds =
        ({ s1 with nextTypeStamp := k }, res)) ∧
    (s1.nextExnStamp = s.nextExnStamp →
      ∀ k, evaluateDecs { s with nextExnStamp := k } env ds =
        ({ s1 with nextExnStamp := k }, res))

private theorem stampMonoTypeExp {σ : Type} (s : State σ) (env : SemEnv Value)
    (es : List AstHOL.Exp)
    (s' : State σ) (r : Result (List Value) Value) (h : evaluate s env es = (s', r)) :
    s.nextTypeStamp ≤ s'.nextTypeStamp := by
  have inv := (isClockIoMono_evaluate (σ := σ)).1 s env es
  simp only [isClockIoMono, h] at inv
  exact inv.2.2.1

private theorem stampMonoExnExp {σ : Type} (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp)
    (s' : State σ) (r : Result (List Value) Value) (h : evaluate s env es = (s', r)) :
    s.nextExnStamp ≤ s'.nextExnStamp := by
  have inv := (isClockIoMono_evaluate (σ := σ)).1 s env es
  simp only [isClockIoMono, h] at inv
  exact inv.2.2.2.1

private theorem stampMonoTypeMatch {σ : Type} (s : State σ) (env : SemEnv Value) (v : Value)
    (clauses : List (Pat × AstHOL.Exp)) (err : Value) (s' : State σ) (r : Result (List Value) Value)
    (h : evaluateMatch s env v clauses err = (s', r)) :
    s.nextTypeStamp ≤ s'.nextTypeStamp := by
  have inv := (isClockIoMono_evaluate (σ := σ)).2.1 s env v clauses err
  simp only [isClockIoMono, h] at inv
  exact inv.2.2.1

private theorem stampMonoExnMatch {σ : Type} (s : State σ) (env : SemEnv Value) (v : Value)
    (clauses : List (Pat × AstHOL.Exp)) (err : Value) (s' : State σ) (r : Result (List Value) Value)
    (h : evaluateMatch s env v clauses err = (s', r)) :
    s.nextExnStamp ≤ s'.nextExnStamp := by
  have inv := (isClockIoMono_evaluate (σ := σ)).2.1 s env v clauses err
  simp only [isClockIoMono, h] at inv
  exact inv.2.2.2.1

private theorem stampMonoTypeDecs {σ : Type} (s : State σ) (env : SemEnv Value) (ds : List Dec)
    (s' : State σ) (r : Result (SemEnv Value) Value) (h : evaluateDecs s env ds = (s', r)) :
    s.nextTypeStamp ≤ s'.nextTypeStamp := by
  have inv := (isClockIoMono_evaluate (σ := σ)).2.2 s env ds
  simp only [isClockIoMono, h] at inv
  exact inv.2.2.1

private theorem stampMonoExnDecs {σ : Type} (s : State σ) (env : SemEnv Value) (ds : List Dec)
    (s' : State σ) (r : Result (SemEnv Value) Value) (h : evaluateDecs s env ds = (s', r)) :
    s.nextExnStamp ≤ s'.nextExnStamp := by
  have inv := (isClockIoMono_evaluate (σ := σ)).2.2 s env ds
  simp only [isClockIoMono, h] at inv
  exact inv.2.2.2.1


private theorem doEvalResTypeStamp {σ β : Type} (values : List Value) (state : State σ) :
    (doEvalRes (β := β) values state).1.nextTypeStamp = state.nextTypeStamp := by
  cases h : doEval values state.evalState with
  | none => simp [doEvalRes, h]
  | some result =>
    rcases result with ⟨env, decs, evalState⟩
    simp [doEvalRes, h]

private theorem doEvalResExnStamp {σ β : Type} (values : List Value) (state : State σ) :
    (doEvalRes (β := β) values state).1.nextExnStamp = state.nextExnStamp := by
  cases h : doEval values state.evalState with
  | none => simp [doEvalRes, h]
  | some result =>
    rcases result with ⟨env, decs, evalState⟩
    simp [doEvalRes, h]

private theorem doEvalResTypeStampEq {σ β : Type} (values : List Value)
  (state : State σ) (k : Nat) :
    doEvalRes (β := β) values { state with nextTypeStamp := k } =
      ({ (doEvalRes (β := β) values state).1 with nextTypeStamp := k },
        (doEvalRes (β := β) values state).2) := by
  cases h : doEval values state.evalState with
  | none => simp [doEvalRes, h]
  | some result =>
    rcases result with ⟨env, decs, evalState⟩
    simp [doEvalRes, h]

private theorem doEvalResExnStampEq {σ β : Type} (values : List Value) (state : State σ) (k : Nat) :
    doEvalRes (β := β) values { state with nextExnStamp := k } =
      ({ (doEvalRes (β := β) values state).1 with nextExnStamp := k },
        (doEvalRes (β := β) values state).2) := by
  cases h : doEval values state.evalState with
  | none => simp [doEvalRes, h]
  | some result =>
    rcases result with ⟨env, decs, evalState⟩
    simp [doEvalRes, h]

private theorem fixClockEvaluateExp {σ : Type} (s : State σ) (env : SemEnv Value)
    (es : List AstHOL.Exp) :
    fixClock s (evaluate s env es) = evaluate s env es :=
  (fixClockEvaluate s env es []).1

private theorem fixClockEvaluateDecs {σ : Type} (s : State σ) (env : SemEnv Value) (ds : List Dec) :
    fixClock s (evaluateDecs s env ds) = evaluateDecs s env ds :=
  (fixClockEvaluate s env [] ds).2

private theorem decClockTypeStamp {σ : Type} (st : State σ) (k : Nat) :
    decClock { st with nextTypeStamp := k } = { decClock st with nextTypeStamp := k } := by
  simp [decClock]

private theorem decClockExnStamp {σ : Type} (st : State σ) (k : Nat) :
    decClock { st with nextExnStamp := k } = { decClock st with nextExnStamp := k } := by
  simp [decClock]

/-- The empty-expression induction case. -/
theorem stampSetExpsNil {σ : Type} (s : State σ) (env : SemEnv Value) :
    StampExpsAt s env [] := by
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The literal induction case. -/
theorem stampSetLit {σ : Type} (s : State σ) (env : SemEnv Value) (lit : Lit) :
    StampExpsAt s env [.lit lit] := by
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The variable induction case. -/
theorem stampSetVar {σ : Type} (s : State σ) (env : SemEnv Value) (name : Ident ModN VarN) :
    StampExpsAt s env [.var name] := by
  intro s1 res hrun
  cases found : nsLookup env.v name
  all_goals simp only [evaluate, found, typeError] at hrun ⊢
  · obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩
  · obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The function induction case. -/
theorem stampSetFn {σ : Type} (s : State σ) (env : SemEnv Value) (name : VarN) (body : AstHOL.Exp) :
    StampExpsAt s env [.fn name body] := by
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The raise induction case. -/
theorem stampSetRaise {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (ih : StampExpsAt s env [expr]) : StampExpsAt s env [.raise expr] := by
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  cases h1 : evaluate s env [expr] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [ih m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [ih m (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [ih m (.val values) h1 |>.1 heq k],
        fun heq k => by rw [ih m (.val values) h1 |>.2 heq k]⟩

/-- The type-annotation induction case. -/
theorem stampSetTannot {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (typ : AstT) (ih : StampExpsAt s env [expr]) : StampExpsAt s env [.tannot expr typ] := by
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  exact ih s1 res hrun

/-- The location-annotation induction case. -/
theorem stampSetLannot {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (loc : Flapjack.Misc.Location.Locs) (ih : StampExpsAt s env [expr]) :
    StampExpsAt s env [.lannot expr loc] := by
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  exact ih s1 res hrun

/-- The recursive-binding induction case. -/
theorem stampSetLetrec {σ : Type} (s : State σ) (env : SemEnv Value)
    (funs : List (VarN × VarN × AstHOL.Exp)) (body : AstHOL.Exp)
    (ih : (funs.map fun (name, _, _) => name).Nodup →
      StampExpsAt s { env with v := buildRecEnv funs env env.v } [body]) :
    StampExpsAt s env [.letrec funs body] := by
  intro s1 res hrun
  by_cases distinct : (funs.map fun (name, _, _) => name).Nodup
  · have target := ih distinct s1 res (by simpa [evaluate, distinct] using hrun)
    simpa [evaluate, distinct] using target
  · simp only [evaluate, distinct, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The empty-match induction case. -/
theorem stampSetMatchNil {σ : Type} (s : State σ) (env : SemEnv Value) (value err : Value) :
    StampMatchAt s env value [] err := by
  intro s1 res hrun
  simp only [evaluateMatch] at hrun ⊢
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The empty-declaration induction case. -/
theorem stampSetDecsNil {σ : Type} (s : State σ) (env : SemEnv Value) :
    StampDecsAt s env [] := by
  intro s1 res hrun
  simp only [evaluateDecs] at hrun ⊢
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The type-abbreviation induction case. -/
theorem stampSetDtabbrev {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (vars : List TvarN) (name : TypeN) (typ : AstT) :
    StampDecsAt s env [.dtabbrev loc vars name typ] := by
  intro s1 res hrun
  simp only [evaluateDecs] at hrun ⊢
  obtain ⟨rfl, rfl⟩ := hrun
  exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The recursive-declaration induction case. -/
theorem stampSetDletrec {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (funs : List (VarN × VarN × AstHOL.Exp)) :
    StampDecsAt s env [.dletrec loc funs] := by
  intro s1 res hrun
  by_cases ok : ((funs.map fun (name, _, _) => name).Nodup &&
      funs.all (fun (_, _, expr) => everyExp (oneConCheck env.c) expr)) = true
  · simp only [evaluateDecs, ok, ite_true] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩
  · simp only [evaluateDecs, ok, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The environment-declaration induction case. -/
theorem stampSetDenv {σ : Type} (s : State σ) (env : SemEnv Value) (name : VarN) :
    StampDecsAt s env [.denv name] := by
  intro s1 res hrun
  cases declared : declareEnv s.evalState env with
  | none =>
    simp only [evaluateDecs, declared, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩
  | some pair =>
    obtain ⟨value, evalState⟩ := pair
    simp only [evaluateDecs, declared] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

private theorem stampEqOfMono {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) (h3 : c = a) : b = a := by
  omega

/-- The expression-list sequencing induction case. -/
theorem stampSetExpsCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (first second : AstHOL.Exp) (rest : List AstHOL.Exp)
    (ih : (∀ middle outcome values, evaluate s env [first] = (middle, outcome) ∧
      outcome = .val values → StampExpsAt middle env (second :: rest)) ∧
      StampExpsAt s env [first]) : StampExpsAt s env (first :: second :: rest) := by
  obtain ⟨tailIH, firstIH⟩ := ih
  intro s1 res hrun
  rw [evaluateConsSource] at hrun
  simp only [evaluateConsSource]
  cases h1 : evaluate s env [first] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [firstIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [firstIH m (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1] at hrun
      cases h2 : evaluate m env (second :: rest) with
      | mk s2 r2 =>
        cases r2 with
        | err error =>
          simp only [h2, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · have hm : m.nextTypeStamp = s.nextTypeStamp :=
              stampEqOfMono (stampMonoTypeExp s env [first] m (.val values) h1)
                (stampMonoTypeExp m env (second :: rest) s2 (.err error) h2) heq
            rw [firstIH m (.val values) h1 |>.1 hm k]
            dsimp only
            rw [tailIH m (.val values) values ⟨h1, rfl⟩ s2 (.err error) h2 |>.1 (by omega) k]
          · have hm : m.nextExnStamp = s.nextExnStamp :=
              stampEqOfMono (stampMonoExnExp s env [first] m (.val values) h1)
                (stampMonoExnExp m env (second :: rest) s2 (.err error) h2) heq
            rw [firstIH m (.val values) h1 |>.2 hm k]
            dsimp only
            rw [tailIH m (.val values) values ⟨h1, rfl⟩ s2 (.err error) h2 |>.2 (by omega) k]
        | val tail =>
          simp only [h2, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · have hm : m.nextTypeStamp = s.nextTypeStamp :=
              stampEqOfMono (stampMonoTypeExp s env [first] m (.val values) h1)
                (stampMonoTypeExp m env (second :: rest) s2 (.val tail) h2) heq
            rw [firstIH m (.val values) h1 |>.1 hm k]
            dsimp only
            rw [tailIH m (.val values) values ⟨h1, rfl⟩ s2 (.val tail) h2 |>.1 (by omega) k]
          · have hm : m.nextExnStamp = s.nextExnStamp :=
              stampEqOfMono (stampMonoExnExp s env [first] m (.val values) h1)
                (stampMonoExnExp m env (second :: rest) s2 (.val tail) h2) heq
            rw [firstIH m (.val values) h1 |>.2 hm k]
            dsimp only
            rw [tailIH m (.val values) values ⟨h1, rfl⟩ s2 (.val tail) h2 |>.2 (by omega) k]

/-- The binding induction case. -/
theorem stampSetLet {σ : Type} (s : State σ) (env : SemEnv Value) (name : Option VarN)
    (bound body : AstHOL.Exp)
    (ih : (∀ middle outcome values, evaluate s env [bound] = (middle, outcome) ∧
        outcome = .val values →
      StampExpsAt middle { env with v := nsOptBind name (headValue values) env.v } [body]) ∧
      StampExpsAt s env [bound]) : StampExpsAt s env [.let_ name bound body] := by
  obtain ⟨bodyIH, boundIH⟩ := ih
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  rw [fixClockEvaluateExp] at hrun
  simp only [fixClockEvaluateExp]
  cases h1 : evaluate s env [bound] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [boundIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [boundIH m (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1] at hrun ⊢
      refine ⟨fun heq k => ?_, fun heq k => ?_⟩
      · have hm : m.nextTypeStamp = s.nextTypeStamp :=
          stampEqOfMono (stampMonoTypeExp s env [bound] m (.val values) h1)
            (stampMonoTypeExp m { env with v := nsOptBind name (headValue values) env.v } [body]
              s1 res hrun) heq
        rw [boundIH m (.val values) h1 |>.1 hm k]
        dsimp only
        rw [bodyIH m (.val values) values ⟨h1, rfl⟩ s1 res hrun |>.1 (by omega) k]
      · have hm : m.nextExnStamp = s.nextExnStamp :=
          stampEqOfMono (stampMonoExnExp s env [bound] m (.val values) h1)
            (stampMonoExnExp m { env with v := nsOptBind name (headValue values) env.v } [body]
              s1 res hrun) heq
        rw [boundIH m (.val values) h1 |>.2 hm k]
        dsimp only
        rw [bodyIH m (.val values) values ⟨h1, rfl⟩ s1 res hrun |>.2 (by omega) k]

/-- The nonempty match induction case. -/
theorem stampSetMatchCons {σ : Type} (s : State σ) (env : SemEnv Value) (x : Value)
    (pat : Pat) (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp)) (err : Value)
    (ih : (∀ bindings, (patBindings pat).Nodup ∧ pmatch env.c s.refs pat x [] = .match bindings →
      StampExpsAt s { env with v := nsAppend (alistToNs bindings) env.v } [expr]) ∧
      ((patBindings pat).Nodup ∧ pmatch env.c s.refs pat x [] = .noMatch →
        StampMatchAt s env x rows err)) : StampMatchAt s env x ((pat, expr) :: rows) err := by
  obtain ⟨bodyIH, restIH⟩ := ih
  intro s1 res hrun
  by_cases distinct : (patBindings pat).Nodup
  · cases matched : pmatch env.c s.refs pat x [] with
    | noMatch =>
      have target := restIH ⟨distinct, matched⟩ s1 res
        (by simpa [evaluateMatch, distinct, matched] using hrun)
      simpa [evaluateMatch, distinct, matched] using target
    | typeError =>
      simp only [evaluateMatch, distinct, matched, typeError] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun _ k => rfl, fun _ k => rfl⟩
    | «match» bindings =>
      have target := bodyIH bindings ⟨distinct, matched⟩ s1 res
        (by simpa [evaluateMatch, distinct, matched] using hrun)
      simpa [evaluateMatch, distinct, matched] using target
  · simp only [evaluateMatch, distinct, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The declaration-list sequencing induction case. -/
theorem stampSetDecsCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (first second : Dec) (rest : List Dec)
    (ih : (∀ middle outcome inner, evaluateDecs s env [first] = (middle, outcome) ∧
      outcome = .val inner → StampDecsAt middle (extendDecEnv inner env) (second :: rest)) ∧
      StampDecsAt s env [first]) : StampDecsAt s env (first :: second :: rest) := by
  obtain ⟨tailIH, firstIH⟩ := ih
  intro s1 res hrun
  rw [evaluateDecsConsSource] at hrun
  simp only [evaluateDecsConsSource]
  cases h1 : evaluateDecs s env [first] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [firstIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [firstIH m (.err error) h1 |>.2 heq k]⟩
    | val inner =>
      simp only [h1] at hrun ⊢
      cases h2 : evaluateDecs m (extendDecEnv inner env) (second :: rest) with
      | mk s2 r2 =>
        simp only [h2, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨fun heq k => ?_, fun heq k => ?_⟩
        · have hm : m.nextTypeStamp = s.nextTypeStamp :=
            stampEqOfMono (stampMonoTypeDecs s env [first] m (.val inner) h1)
              (stampMonoTypeDecs m (extendDecEnv inner env) (second :: rest) s2 r2 h2) heq
          rw [firstIH m (.val inner) h1 |>.1 hm k]
          dsimp only
          rw [tailIH m (.val inner) inner ⟨h1, rfl⟩ s2 r2 h2 |>.1 (by omega) k]
        · have hm : m.nextExnStamp = s.nextExnStamp :=
            stampEqOfMono (stampMonoExnDecs s env [first] m (.val inner) h1)
              (stampMonoExnDecs m (extendDecEnv inner env) (second :: rest) s2 r2 h2) heq
          rw [firstIH m (.val inner) h1 |>.2 hm k]
          dsimp only
          rw [tailIH m (.val inner) inner ⟨h1, rfl⟩ s2 r2 h2 |>.2 (by omega) k]

/-- The module-declaration induction case. -/
theorem stampSetDmod {σ : Type} (s : State σ) (env : SemEnv Value) (name : ModN) (decs : List Dec)
    (ih : StampDecsAt s env decs) : StampDecsAt s env [.dmod name decs] := by
  intro s1 res hrun
  simp only [evaluateDecs] at hrun ⊢
  cases h1 : evaluateDecs s env decs with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [ih m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [ih m (.err error) h1 |>.2 heq k]⟩
    | val inner =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [ih m (.val inner) h1 |>.1 heq k],
        fun heq k => by rw [ih m (.val inner) h1 |>.2 heq k]⟩

/-- The local-declaration induction case. -/
theorem stampSetDlocal {σ : Type} (s : State σ) (env : SemEnv Value)
    (localDecs decs : List Dec)
    (ih : (∀ middle outcome inner, evaluateDecs s env localDecs = (middle, outcome) ∧
      outcome = .val inner → StampDecsAt middle (extendDecEnv inner env) decs) ∧
      StampDecsAt s env localDecs) : StampDecsAt s env [.dlocal localDecs decs] := by
  obtain ⟨bodyIH, localIH⟩ := ih
  intro s1 res hrun
  simp only [evaluateDecs] at hrun ⊢
  rw [fixClockEvaluateDecs] at hrun
  simp only [fixClockEvaluateDecs]
  cases h1 : evaluateDecs s env localDecs with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [localIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [localIH m (.err error) h1 |>.2 heq k]⟩
    | val inner =>
      simp only [h1] at hrun ⊢
      refine ⟨fun heq k => ?_, fun heq k => ?_⟩
      · have hm : m.nextTypeStamp = s.nextTypeStamp :=
          stampEqOfMono (stampMonoTypeDecs s env localDecs m (.val inner) h1)
            (stampMonoTypeDecs m (extendDecEnv inner env) decs s1 res hrun) heq
        rw [localIH m (.val inner) h1 |>.1 hm k]
        dsimp only
        rw [bodyIH m (.val inner) inner ⟨h1, rfl⟩ s1 res hrun |>.1 (by omega) k]
      · have hm : m.nextExnStamp = s.nextExnStamp :=
          stampEqOfMono (stampMonoExnDecs s env localDecs m (.val inner) h1)
            (stampMonoExnDecs m (extendDecEnv inner env) decs s1 res hrun) heq
        rw [localIH m (.val inner) h1 |>.2 hm k]
        dsimp only
        rw [bodyIH m (.val inner) inner ⟨h1, rfl⟩ s1 res hrun |>.2 (by omega) k]

/-- The handle induction case. -/
theorem stampSetHandle {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (rows : List (Pat × AstHOL.Exp))
    (ih : (∀ middle outcome err value, evaluate s env [expr] = (middle, outcome) ∧
       outcome = .err err ∧ err = .raise value ∧
       canPmatchAll env.c middle.refs (rows.map Prod.fst) value = true →
       StampMatchAt middle env value rows value) ∧ StampExpsAt s env [expr]) :
    StampExpsAt s env [.handle expr rows] := by
  obtain ⟨matchIH, exprIH⟩ := ih
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  rw [fixClockEvaluateExp] at hrun
  simp only [fixClockEvaluateExp]
  cases h1 : evaluate s env [expr] with
  | mk m r1 =>
    cases r1 with
    | val values =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [exprIH m (.val values) h1 |>.1 heq k],
        fun heq k => by rw [exprIH m (.val values) h1 |>.2 heq k]⟩
    | err error =>
      cases error with
      | abort abort =>
        simp only [h1, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨fun heq k => by rw [exprIH m (.err (.abort abort)) h1 |>.1 heq k],
          fun heq k => by rw [exprIH m (.err (.abort abort)) h1 |>.2 heq k]⟩
      | raise value =>
        simp only [h1] at hrun
        by_cases matched : canPmatchAll env.c m.refs (rows.map Prod.fst) value = true
        · rw [ite_eq_left matched] at hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · have hm : m.nextTypeStamp = s.nextTypeStamp :=
              stampEqOfMono (stampMonoTypeExp s env [expr] m (.err (.raise value)) h1)
                (stampMonoTypeMatch m env value rows value s1 res hrun) heq
            rw [exprIH m (.err (.raise value)) h1 |>.1 hm k]
            dsimp only
            rw [ite_eq_left matched]
            rw [matchIH m (.err (.raise value)) (.raise value) value ⟨h1, rfl, rfl, matched⟩
              s1 res hrun |>.1 (by omega) k]
          · have hm : m.nextExnStamp = s.nextExnStamp :=
              stampEqOfMono (stampMonoExnExp s env [expr] m (.err (.raise value)) h1)
                (stampMonoExnMatch m env value rows value s1 res hrun) heq
            rw [exprIH m (.err (.raise value)) h1 |>.2 hm k]
            dsimp only
            rw [ite_eq_left matched]
            rw [matchIH m (.err (.raise value)) (.raise value) value ⟨h1, rfl, rfl, matched⟩
              s1 res hrun |>.2 (by omega) k]
        · rw [ite_eq_right matched] at hrun
          simp only [typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [exprIH m (.err (.raise value)) h1 |>.1 heq k]
            dsimp only
            rw [ite_eq_right matched]
            simp only [typeError]
          · rw [exprIH m (.err (.raise value)) h1 |>.2 heq k]
            dsimp only
            rw [ite_eq_right matched]
            simp only [typeError]

/-- The logging induction case. -/
theorem stampSetLog {σ : Type} (s : State σ) (env : SemEnv Value) (op : Lop)
    (first second : AstHOL.Exp)
    (ih : (∀ middle outcome values selection branch, evaluate s env [first] = (middle, outcome) ∧
      outcome = .val values ∧ doLog op (headValue values) second = some selection ∧
      selection = .exp branch → StampExpsAt middle env [branch]) ∧ StampExpsAt s env [first]) :
    StampExpsAt s env [.log op first second] := by
  obtain ⟨branchIH, firstIH⟩ := ih
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  rw [fixClockEvaluateExp] at hrun
  simp only [fixClockEvaluateExp]
  cases h1 : evaluate s env [first] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [firstIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [firstIH m (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1] at hrun
      cases hlog : doLog op (headValue values) second with
      | none =>
        rw [hlog] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨fun heq k => ?_, fun heq k => ?_⟩
        · rw [firstIH m (.val values) h1 |>.1 heq k]
          dsimp only
          rw [hlog]
          simp only [typeError]
        · rw [firstIH m (.val values) h1 |>.2 heq k]
          dsimp only
          rw [hlog]
          simp only [typeError]
      | some selection =>
        cases selection with
        | val value =>
          rw [hlog] at hrun
          simp only [Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [firstIH m (.val values) h1 |>.1 heq k]
            dsimp only
            rw [hlog]
          · rw [firstIH m (.val values) h1 |>.2 heq k]
            dsimp only
            rw [hlog]
        | exp branch =>
          rw [hlog] at hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · have hm : m.nextTypeStamp = s.nextTypeStamp :=
              stampEqOfMono (stampMonoTypeExp s env [first] m (.val values) h1)
                (stampMonoTypeExp m env [branch] s1 res hrun) heq
            rw [firstIH m (.val values) h1 |>.1 hm k]
            dsimp only
            rw [hlog]
            dsimp only
            rw [branchIH m (.val values) values (.exp branch) branch ⟨h1, rfl, hlog, rfl⟩
              s1 res hrun |>.1 (by omega) k]
          · have hm : m.nextExnStamp = s.nextExnStamp :=
              stampEqOfMono (stampMonoExnExp s env [first] m (.val values) h1)
                (stampMonoExnExp m env [branch] s1 res hrun) heq
            rw [firstIH m (.val values) h1 |>.2 hm k]
            dsimp only
            rw [hlog]
            dsimp only
            rw [branchIH m (.val values) values (.exp branch) branch ⟨h1, rfl, hlog, rfl⟩
              s1 res hrun |>.2 (by omega) k]

/-- The conditional induction case. -/
theorem stampSetIf {σ : Type} (s : State σ) (env : SemEnv Value) (cond yes no : AstHOL.Exp)
    (ih : (∀ middle outcome values branch, evaluate s env [cond] = (middle, outcome) ∧
      outcome = .val values ∧ doIf (headValue values) yes no = some branch →
      StampExpsAt middle env [branch]) ∧ StampExpsAt s env [cond]) :
    StampExpsAt s env [.if_ cond yes no] := by
  obtain ⟨branchIH, condIH⟩ := ih
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  rw [fixClockEvaluateExp] at hrun
  simp only [fixClockEvaluateExp]
  cases h1 : evaluate s env [cond] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [condIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [condIH m (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1] at hrun
      cases hif : doIf (headValue values) yes no with
      | none =>
        rw [hif] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨fun heq k => ?_, fun heq k => ?_⟩
        · rw [condIH m (.val values) h1 |>.1 heq k]
          dsimp only
          rw [hif]
          simp only [typeError]
        · rw [condIH m (.val values) h1 |>.2 heq k]
          dsimp only
          rw [hif]
          simp only [typeError]
      | some branch =>
        rw [hif] at hrun
        refine ⟨fun heq k => ?_, fun heq k => ?_⟩
        · have hm : m.nextTypeStamp = s.nextTypeStamp :=
            stampEqOfMono (stampMonoTypeExp s env [cond] m (.val values) h1)
              (stampMonoTypeExp m env [branch] s1 res hrun) heq
          rw [condIH m (.val values) h1 |>.1 hm k]
          dsimp only
          rw [hif]
          dsimp only
          rw [branchIH m (.val values) values branch ⟨h1, rfl, hif⟩ s1 res hrun |>.1 (by omega) k]
        · have hm : m.nextExnStamp = s.nextExnStamp :=
            stampEqOfMono (stampMonoExnExp s env [cond] m (.val values) h1)
              (stampMonoExnExp m env [branch] s1 res hrun) heq
          rw [condIH m (.val values) h1 |>.2 hm k]
          dsimp only
          rw [hif]
          dsimp only
          rw [branchIH m (.val values) values branch ⟨h1, rfl, hif⟩ s1 res hrun |>.2 (by omega) k]

/-- The match-expression induction case. -/
theorem stampSetMat {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (rows : List (Pat × AstHOL.Exp))
    (ih : (∀ middle outcome values, evaluate s env [expr] = (middle, outcome) ∧
       outcome = .val values ∧
       canPmatchAll env.c middle.refs (rows.map Prod.fst) (headValue values) = true →
       StampMatchAt middle env (headValue values) rows bindExnV) ∧ StampExpsAt s env [expr]) :
    StampExpsAt s env [.mat expr rows] := by
  obtain ⟨matchIH, exprIH⟩ := ih
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  rw [fixClockEvaluateExp] at hrun
  simp only [fixClockEvaluateExp]
  cases h1 : evaluate s env [expr] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [exprIH m (.err error) h1 |>.1 heq k],
        fun heq k => by rw [exprIH m (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1] at hrun
      by_cases matched : canPmatchAll env.c m.refs (rows.map Prod.fst) (headValue values) = true
      · rw [ite_eq_left matched] at hrun
        refine ⟨fun heq k => ?_, fun heq k => ?_⟩
        · have hm : m.nextTypeStamp = s.nextTypeStamp :=
            stampEqOfMono (stampMonoTypeExp s env [expr] m (.val values) h1)
              (stampMonoTypeMatch m env (headValue values) rows bindExnV s1 res hrun) heq
          rw [exprIH m (.val values) h1 |>.1 hm k]
          dsimp only
          simp only [matched, ite_true]
          rw [matchIH m (.val values) values ⟨h1, rfl, matched⟩ s1 res hrun |>.1 (by omega) k]
        · have hm : m.nextExnStamp = s.nextExnStamp :=
            stampEqOfMono (stampMonoExnExp s env [expr] m (.val values) h1)
              (stampMonoExnMatch m env (headValue values) rows bindExnV s1 res hrun) heq
          rw [exprIH m (.val values) h1 |>.2 hm k]
          dsimp only
          simp only [matched, ite_true]
          rw [matchIH m (.val values) values ⟨h1, rfl, matched⟩ s1 res hrun |>.2 (by omega) k]
      · rw [ite_eq_right matched] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨fun heq k => ?_, fun heq k => ?_⟩
        · rw [exprIH m (.val values) h1 |>.1 heq k]
          dsimp only
          rw [ite_eq_right matched]
          simp only [typeError]
        · rw [exprIH m (.val values) h1 |>.2 heq k]
          dsimp only
          rw [ite_eq_right matched]
          simp only [typeError]

/-- The constructor induction case. -/
theorem stampSetCon {σ : Type} (s : State σ) (env : SemEnv Value) (name : Option (Ident ModN ConN))
    (args : List AstHOL.Exp)
    (ih : doConCheck env.c name args.length = true → StampExpsAt s env args.reverse) :
    StampExpsAt s env [.con name args] := by
  intro s1 res hrun
  by_cases checked : doConCheck env.c name args.length = true
  · simp only [evaluate, checked, ite_true] at hrun ⊢
    cases h1 : evaluate s env args.reverse with
    | mk m r1 =>
      cases r1 with
      | err error =>
        simp only [h1, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨fun heq k => by rw [ih checked _ (.err error) h1 |>.1 heq k],
          fun heq k => by rw [ih checked _ (.err error) h1 |>.2 heq k]⟩
      | val values =>
        simp only [h1] at hrun
        cases conv : buildConv env.c name values.reverse with
        | none =>
          simp only [conv, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [ih checked _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [conv, typeError]
          · rw [ih checked _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [conv, typeError]
        | some v =>
          simp only [conv, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [ih checked _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [conv]
          · rw [ih checked _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [conv]
  · simp only [evaluate, checked, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The binding-declaration induction case. -/
theorem stampSetDlet {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (pat : Pat) (expr : AstHOL.Exp)
    (ih : (patBindings pat).Nodup ∧ everyExp (oneConCheck env.c) expr = true →
      StampExpsAt s env [expr]) : StampDecsAt s env [.dlet loc pat expr] := by
  intro s1 res hrun
  by_cases ok : ((patBindings pat).Nodup && everyExp (oneConCheck env.c) expr) = true
  · simp only [evaluateDecs, ok, ite_true] at hrun ⊢
    have checked : (patBindings pat).Nodup ∧ everyExp (oneConCheck env.c) expr = true := by
      simpa using ok
    cases h1 : evaluate s env [expr] with
    | mk m r1 =>
      cases r1 with
      | err error =>
        simp only [h1, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        exact ⟨fun heq k => by rw [ih checked _ (.err error) h1 |>.1 heq k],
          fun heq k => by rw [ih checked _ (.err error) h1 |>.2 heq k]⟩
      | val values =>
        simp only [h1] at hrun
        cases matched : pmatch env.c m.refs pat (headValue values) [] with
        | noMatch =>
          simp only [matched, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [ih checked _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [matched]
          · rw [ih checked _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [matched]
        | typeError =>
          simp only [matched, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [ih checked _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [matched, typeError]
          · rw [ih checked _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [matched, typeError]
        | «match» bindings =>
          simp only [matched, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [ih checked _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [matched]
          · rw [ih checked _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [matched]
  · simp only [evaluateDecs, ok, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The datatype-declaration induction case. -/
theorem stampSetDtype {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (types : TypeDef) :
    StampDecsAt s env [.dtype loc types] := by
  intro s1 res hrun
  by_cases dup : types.all checkDupCtors = true
  · simp only [evaluateDecs, dup, ite_true] at hrun ⊢
    simp only [Prod.mk.injEq] at hrun
    obtain ⟨hs1, hres⟩ := hrun
    subst hs1
    subst hres
    refine ⟨fun heq k => ?_, fun heq k => ?_⟩
    · have hlen : types.length = 0 := by
        have h := heq
        dsimp only at h
        omega
      have hempty : types = [] := by
        cases types with
        | nil => rfl
        | cons head tail =>
          simp only [List.length_cons] at hlen
          omega
      subst hempty
      simp [buildTdefs]
    · simp
  · simp only [evaluateDecs, dup, typeError] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := hrun
    exact ⟨fun _ k => rfl, fun _ k => rfl⟩

/-- The exception-declaration induction case. -/
theorem stampSetDexn {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (name : ConN) (types : List AstT) :
    StampDecsAt s env [.dexn loc name types] := by
  intro s1 res hrun
  simp only [evaluateDecs] at hrun ⊢
  simp only [Prod.mk.injEq] at hrun
  obtain ⟨hs1, hres⟩ := hrun
  subst hs1
  subst hres
  refine ⟨fun heq k => ?_, fun heq k => ?_⟩
  · simp
  · have h := heq
    dsimp only at h
    omega

private theorem fixClockDoEvalRes {σ : Type} (values : List Value) (state : State σ) :
    fixClock state (doEvalRes (β := Value) values state) = doEvalRes (β := Value) values state := by
  have hmin : min state.clock state.clock = state.clock := by omega
  cases h : doEval values state.evalState with
  | none => simp only [fixClock, doEvalRes, h, hmin]
  | some triple =>
    obtain ⟨env, decs, evalState⟩ := triple
    simp only [fixClock, doEvalRes, h, hmin]

private theorem doEvalRes_nts {σ : Type} (values : List Value) (state : State σ) :
    (doEvalRes (β := Value) values state).1.nextTypeStamp = state.nextTypeStamp := by
  cases h : doEval values state.evalState with
  | none => simp only [doEvalRes, h]
  | some triple =>
    obtain ⟨env, decs, evalState⟩ := triple
    simp only [doEvalRes, h]

private theorem doEvalRes_nes {σ : Type} (values : List Value) (state : State σ) :
    (doEvalRes (β := Value) values state).1.nextExnStamp = state.nextExnStamp := by
  cases h : doEval values state.evalState with
  | none => simp only [doEvalRes, h]
  | some triple =>
    obtain ⟨env, decs, evalState⟩ := triple
    simp only [doEvalRes, h]

private theorem doEvalRes_nts_update {σ : Type} (values : List Value) (state : State σ) (k : Nat) :
    doEvalRes (β := Value) values { state with nextTypeStamp := k } =
      ({ (doEvalRes (β := Value) values state).1 with nextTypeStamp := k },
        (doEvalRes (β := Value) values state).2) := by
  cases h : doEval values state.evalState with
  | none => simp only [doEvalRes, h]
  | some triple =>
    obtain ⟨env, decs, evalState⟩ := triple
    simp only [doEvalRes, h]

private theorem doEvalRes_nes_update {σ : Type} (values : List Value) (state : State σ) (k : Nat) :
    doEvalRes (β := Value) values { state with nextExnStamp := k } =
      ({ (doEvalRes (β := Value) values state).1 with nextExnStamp := k },
        (doEvalRes (β := Value) values state).2) := by
  cases h : doEval values state.evalState with
  | none => simp only [doEvalRes, h]
  | some triple =>
    obtain ⟨env, decs, evalState⟩ := triple
    simp only [doEvalRes, h]


/-- The application induction case. -/
theorem stampSetApp {σ : Type} (s : State σ) (env : SemEnv Value) (op : Op) (args : List AstHOL.Exp)
    (ih :
      (∀ (middle : State σ) (outcome : Result (List Value) Value) (values : List Value)
          (pair : SemEnv Value × AstHOL.Exp) (callEnv : SemEnv Value) (body : AstHOL.Exp),
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .funApp ∧ doOpApp values.reverse = some pair ∧
        pair = (callEnv, body) ∧ middle.clock ≠ 0 → StampExpsAt (decClock middle) callEnv [body]) ∧
      (∀ (middle : State σ) (outcome : Result (List Value) Value) (values : List Value)
          (decoded : State σ) (decodedResult : Result (SemEnv Value × List Dec) Value)
          (pair : SemEnv Value × List Dec) (evalEnv : SemEnv Value) (decs : List Dec),
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .evalOp ∧ doEvalRes values.reverse middle = (decoded, decodedResult) ∧
        decodedResult = .val pair ∧ pair = (evalEnv, decs) ∧ decoded.clock ≠ 0 →
        StampDecsAt (decClock decoded) evalEnv decs) ∧
      (∀ (middle : State σ) (outcome : Result (List Value) Value) (values : List Value)
          (mode : ThunkMode) (thunk : Value) (pair : SemEnv Value × AstHOL.Exp)
          (callEnv : SemEnv Value) (body : AstHOL.Exp),
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .force ∧ destThunk values.reverse middle.refs = .isThunk mode thunk ∧
        mode = .notEvaluated ∧ doOpApp [thunk, .conv none []] = some pair ∧
        pair = (callEnv, body) ∧ middle.clock ≠ 0 → StampExpsAt (decClock middle) callEnv [body]) ∧
      StampExpsAt s env args.reverse) : StampExpsAt s env [.app op args] := by
  obtain ⟨funAppIH, evalOpIH, forceIH, argsIH⟩ := ih
  intro s1 res hrun
  simp only [evaluate] at hrun ⊢
  rw [fixClockEvaluateExp] at hrun
  simp only [fixClockEvaluateExp]
  cases h1 : evaluate s env args.reverse with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨fun heq k => by rw [argsIH _ (.err error) h1 |>.1 heq k],
        fun heq k => by rw [argsIH _ (.err error) h1 |>.2 heq k]⟩
    | val values =>
      simp only [h1] at hrun
      cases cls : getOpClass op with
      | funApp =>
        simp only [cls] at hrun ⊢
        cases app : doOpApp values.reverse with
        | none =>
          simp only [app, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [argsIH _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [app, typeError]
          · rw [argsIH _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [app, typeError]
        | some pair =>
          obtain ⟨callEnv, body⟩ := pair
          simp only [app] at hrun ⊢
          by_cases zero : m.clock = 0
          · rw [ite_eq_left zero] at hrun
            simp only [timeoutError, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨fun heq k => ?_, fun heq k => ?_⟩
            · rw [argsIH _ (.val values) h1 |>.1 heq k]
              dsimp only
              simp only [app]
              rw [ite_eq_left zero]
              simp only [timeoutError]
            · rw [argsIH _ (.val values) h1 |>.2 heq k]
              dsimp only
              simp only [app]
              rw [ite_eq_left zero]
              simp only [timeoutError]
          · rw [ite_eq_right zero] at hrun
            refine ⟨fun heq k => ?_, fun heq k => ?_⟩
            · have hm : m.nextTypeStamp = s.nextTypeStamp :=
                stampEqOfMono (stampMonoTypeExp s env args.reverse m (.val values) h1)
                  (by
                    have h3 := stampMonoTypeExp (decClock m) callEnv [body] s1 res hrun
                    dsimp only [decClock] at h3
                    exact h3) heq
              rw [argsIH _ (.val values) h1 |>.1 hm k]
              dsimp only
              simp only [app]
              rw [ite_eq_right zero]
              have key := funAppIH m (.val values) values (callEnv, body) callEnv body
                ⟨h1, rfl, cls, app, rfl, zero⟩ s1 res hrun
              simp only [decClock] at key ⊢
              have hn : s1.nextTypeStamp = m.nextTypeStamp := by omega
              rw [key.1 hn k]
            · have hm : m.nextExnStamp = s.nextExnStamp :=
                stampEqOfMono (stampMonoExnExp s env args.reverse m (.val values) h1)
                  (by
                    have h3 := stampMonoExnExp (decClock m) callEnv [body] s1 res hrun
                    dsimp only [decClock] at h3
                    exact h3) heq
              rw [argsIH _ (.val values) h1 |>.2 hm k]
              dsimp only
              simp only [app]
              rw [ite_eq_right zero]
              have key := funAppIH m (.val values) values (callEnv, body) callEnv body
                ⟨h1, rfl, cls, app, rfl, zero⟩ s1 res hrun
              simp only [decClock] at key ⊢
              have hn : s1.nextExnStamp = m.nextExnStamp := by omega
              rw [key.2 hn k]
      | force =>
        simp only [cls] at hrun ⊢
        cases thunk : destThunk values.reverse m.refs with
        | badRef =>
          simp only [thunk, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [argsIH _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [thunk, typeError]
          · rw [argsIH _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [thunk, typeError]
        | notThunk =>
          simp only [thunk, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [argsIH _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [thunk, typeError]
          · rw [argsIH _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [thunk, typeError]
        | isThunk mode thunkValue =>
          cases mode with
          | evaluated =>
            simp only [thunk, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨fun heq k => ?_, fun heq k => ?_⟩
            · rw [argsIH _ (.val values) h1 |>.1 heq k]
              dsimp only
              simp only [thunk]
            · rw [argsIH _ (.val values) h1 |>.2 heq k]
              dsimp only
              simp only [thunk]
          | notEvaluated =>
            simp only [thunk] at hrun ⊢
            cases app : doOpApp [thunkValue, .conv none []] with
            | none =>
              simp only [app, typeError, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              refine ⟨fun heq k => ?_, fun heq k => ?_⟩
              · rw [argsIH _ (.val values) h1 |>.1 heq k]
                dsimp only
                simp only [thunk, app, typeError]
              · rw [argsIH _ (.val values) h1 |>.2 heq k]
                dsimp only
                simp only [thunk, app, typeError]
            | some pair =>
              obtain ⟨callEnv, body⟩ := pair
              simp only [app] at hrun ⊢
              by_cases zero : m.clock = 0
              · rw [ite_eq_left zero] at hrun
                simp only [timeoutError, Prod.mk.injEq] at hrun
                obtain ⟨rfl, rfl⟩ := hrun
                refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                · rw [argsIH _ (.val values) h1 |>.1 heq k]
                  dsimp only
                  simp only [thunk, app]
                  rw [ite_eq_left zero]
                  simp only [timeoutError]
                · rw [argsIH _ (.val values) h1 |>.2 heq k]
                  dsimp only
                  simp only [thunk, app]
                  rw [ite_eq_left zero]
                  simp only [timeoutError]
              · rw [ite_eq_right zero] at hrun
                cases next : evaluate (decClock m) callEnv [body] with
                | mk nx nr =>
                  cases nr with
                  | err error =>
                    simp only [next, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                    · have hm : m.nextTypeStamp = s.nextTypeStamp :=
                        stampEqOfMono (stampMonoTypeExp s env args.reverse m (.val values) h1)
                          (by
                            have h3 := stampMonoTypeExp (decClock m) callEnv [body] nx (.err error)
                              next
                            dsimp only [decClock] at h3
                            exact h3) heq
                      rw [argsIH _ (.val values) h1 |>.1 hm k]
                      dsimp only
                      simp only [thunk, app]
                      rw [ite_eq_right zero]
                      have key := forceIH m (.val values) values .notEvaluated thunkValue
                        (callEnv, body)
                        callEnv body ⟨h1, rfl, cls, thunk, rfl, app, rfl, zero⟩ nx (.err error) next
                      simp only [decClock] at key ⊢
                      have hn : nx.nextTypeStamp = m.nextTypeStamp := by omega
                      rw [key.1 hn k]
                    · have hm : m.nextExnStamp = s.nextExnStamp :=
                        stampEqOfMono (stampMonoExnExp s env args.reverse m (.val values) h1)
                          (by
                            have h3 := stampMonoExnExp (decClock m) callEnv [body] nx (.err error)
                              next
                            dsimp only [decClock] at h3
                            exact h3) heq
                      rw [argsIH _ (.val values) h1 |>.2 hm k]
                      dsimp only
                      simp only [thunk, app]
                      rw [ite_eq_right zero]
                      have key := forceIH m (.val values) values .notEvaluated thunkValue
                        (callEnv, body)
                        callEnv body ⟨h1, rfl, cls, thunk, rfl, app, rfl, zero⟩ nx (.err error) next
                      simp only [decClock] at key ⊢
                      have hn : nx.nextExnStamp = m.nextExnStamp := by omega
                      rw [key.2 hn k]
                  | val newValues =>
                    simp only [next] at hrun
                    cases upd : updateThunk values.reverse nx.refs newValues with
                    | none =>
                      simp only [upd, typeError, Prod.mk.injEq] at hrun
                      obtain ⟨rfl, rfl⟩ := hrun
                      refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                      · have hm : m.nextTypeStamp = s.nextTypeStamp :=
                          stampEqOfMono (stampMonoTypeExp s env args.reverse m (.val values) h1)
                            (by
                              have h3 := stampMonoTypeExp (decClock m) callEnv [body] nx
                                (.val newValues)
                                next
                              dsimp only [decClock] at h3
                              exact h3) heq
                        rw [argsIH _ (.val values) h1 |>.1 hm k]
                        dsimp only
                        simp only [thunk, app]
                        rw [ite_eq_right zero]
                        have key := forceIH m (.val values) values .notEvaluated thunkValue
                          (callEnv, body)
                          callEnv body ⟨h1, rfl, cls, thunk, rfl, app, rfl, zero⟩ nx
                            (.val newValues) next
                        simp only [decClock] at key ⊢
                        have hn : nx.nextTypeStamp = m.nextTypeStamp := by omega
                        rw [key.1 hn k]
                        dsimp only
                        simp only [upd, typeError]
                      · have hm : m.nextExnStamp = s.nextExnStamp :=
                          stampEqOfMono (stampMonoExnExp s env args.reverse m (.val values) h1)
                            (by
                              have h3 := stampMonoExnExp (decClock m) callEnv [body] nx
                                (.val newValues)
                                next
                              dsimp only [decClock] at h3
                              exact h3) heq
                        rw [argsIH _ (.val values) h1 |>.2 hm k]
                        dsimp only
                        simp only [thunk, app]
                        rw [ite_eq_right zero]
                        have key := forceIH m (.val values) values .notEvaluated thunkValue
                          (callEnv, body)
                          callEnv body ⟨h1, rfl, cls, thunk, rfl, app, rfl, zero⟩ nx
                            (.val newValues) next
                        simp only [decClock] at key ⊢
                        have hn : nx.nextExnStamp = m.nextExnStamp := by omega
                        rw [key.2 hn k]
                        dsimp only
                        simp only [upd, typeError]
                    | some refs =>
                      simp only [upd, Prod.mk.injEq] at hrun
                      obtain ⟨hs1, hres⟩ := hrun
                      have hs1t : nx.nextTypeStamp = s1.nextTypeStamp := by
                        have h := congrArg (fun st : State σ => st.nextTypeStamp) hs1
                        dsimp only at h
                        omega
                      have hs1e : nx.nextExnStamp = s1.nextExnStamp := by
                        have h := congrArg (fun st : State σ => st.nextExnStamp) hs1
                        dsimp only at h
                        omega
                      refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                      · have hm : m.nextTypeStamp = s.nextTypeStamp := by
                          have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                          have h3 := stampMonoTypeExp (decClock m) callEnv [body] nx
                            (.val newValues)
                            next
                          dsimp only [decClock] at h3
                          omega
                        rw [argsIH _ (.val values) h1 |>.1 hm k]
                        dsimp only
                        simp only [thunk, app]
                        rw [ite_eq_right zero]
                        have key := forceIH m (.val values) values .notEvaluated thunkValue
                          (callEnv, body)
                          callEnv body ⟨h1, rfl, cls, thunk, rfl, app, rfl, zero⟩ nx
                            (.val newValues) next
                        simp only [decClock] at key ⊢
                        have hn : nx.nextTypeStamp = m.nextTypeStamp := by omega
                        rw [key.1 hn k]
                        dsimp only
                        simp only [upd]
                        subst hs1
                        subst hres
                        simp
                      · have hm : m.nextExnStamp = s.nextExnStamp := by
                          have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                          have h3 := stampMonoExnExp (decClock m) callEnv [body] nx (.val newValues)
                            next
                          dsimp only [decClock] at h3
                          omega
                        rw [argsIH _ (.val values) h1 |>.2 hm k]
                        dsimp only
                        simp only [thunk, app]
                        rw [ite_eq_right zero]
                        have key := forceIH m (.val values) values .notEvaluated thunkValue
                          (callEnv, body)
                          callEnv body ⟨h1, rfl, cls, thunk, rfl, app, rfl, zero⟩ nx
                            (.val newValues) next
                        simp only [decClock] at key ⊢
                        have hn : nx.nextExnStamp = m.nextExnStamp := by omega
                        rw [key.2 hn k]
                        dsimp only
                        simp only [upd]
                        subst hs1
                        subst hres
                        simp

      | evalOp =>
        simp only [cls] at hrun ⊢
        rw [fixClockDoEvalRes] at hrun
        generalize dec : doEvalRes values.reverse m = p at hrun ⊢
        cases p with
        | mk decoded decodedResult =>
          cases decodedResult with
          | err error =>
            simp only [Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨fun heq k => ?_, fun heq k => ?_⟩
            ·
              have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
              have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                have h := doEvalResTypeStamp (β := Value) values.reverse m
                rw [dec] at h
                simpa using h
              have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
              rw [argsIH _ (.val values) h1 |>.1 hm k]
              dsimp only
              rw [fixClockDoEvalRes]
              try rw [doEvalResTypeStampEq, dec]
              try dsimp only
            ·
              have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
              have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                have h := doEvalResExnStamp (β := Value) values.reverse m
                rw [dec] at h
                simpa using h
              have hm : m.nextExnStamp = s.nextExnStamp := by omega
              rw [argsIH _ (.val values) h1 |>.2 hm k]
              dsimp only
              rw [fixClockDoEvalRes]
              try rw [doEvalResExnStampEq, dec]
              try dsimp only
          | val pair =>
            obtain ⟨evalEnv, decs⟩ := pair
            simp only [fixClockEvaluateDecs] at hrun
            generalize next : evaluateDecs (decClock decoded) evalEnv decs = q at hrun ⊢
            cases q with
            | mk nst nres =>
              cases nres with
              | val newEnv =>
                by_cases zero : decoded.clock = 0
                · rw [ite_eq_left zero] at hrun
                  simp only [timeoutError, Prod.mk.injEq] at hrun
                  obtain ⟨rfl, rfl⟩ := hrun
                  refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                  ·
                    have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                    have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                      have h := doEvalResTypeStamp (β := Value) values.reverse m
                      rw [dec] at h
                      simpa using h
                    have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
                    rw [argsIH _ (.val values) h1 |>.1 hm k]
                    dsimp only
                    rw [fixClockDoEvalRes]
                    try rw [doEvalResTypeStampEq, dec]
                    try dsimp only
                    rw [ite_eq_left zero]
                    try simp only [timeoutError]
                  ·
                    have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                    have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                      have h := doEvalResExnStamp (β := Value) values.reverse m
                      rw [dec] at h
                      simpa using h
                    have hm : m.nextExnStamp = s.nextExnStamp := by omega
                    rw [argsIH _ (.val values) h1 |>.2 hm k]
                    dsimp only
                    rw [fixClockDoEvalRes]
                    try rw [doEvalResExnStampEq, dec]
                    try dsimp only
                    rw [ite_eq_left zero]
                    try simp only [timeoutError]
                · rw [ite_eq_right zero] at hrun
                  cases denv : declareEnv nst.evalState (extendDecEnv newEnv evalEnv) with
                  | none =>
                    simp only [denv, typeError, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                    ·
                      have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                        have h := doEvalResTypeStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoTypeDecs (decClock decoded) evalEnv decs nst (.val newEnv)
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.1 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResTypeStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockTypeStamp]
                      have hn : nst.nextTypeStamp = (decClock decoded).nextTypeStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.val newEnv) next
                      simp only [decClock] at key ⊢
                      rw [key.1 hn k]
                      simp only [denv, typeError]
                      try simp
                    ·
                      have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                        have h := doEvalResExnStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoExnDecs (decClock decoded) evalEnv decs nst (.val newEnv)
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextExnStamp = s.nextExnStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.2 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResExnStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockExnStamp]
                      have hn : nst.nextExnStamp = (decClock decoded).nextExnStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.val newEnv) next
                      simp only [decClock] at key ⊢
                      rw [key.2 hn k]
                      simp only [denv, typeError]
                      try simp
                  | some found =>
                    obtain ⟨value, evalState⟩ := found
                    simp only [denv, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                    ·
                      have hns : nst.nextTypeStamp = s.nextTypeStamp := by
                        dsimp only at heq
                        omega
                      have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                        have h := doEvalResTypeStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoTypeDecs (decClock decoded) evalEnv decs nst (.val newEnv)
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.1 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResTypeStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockTypeStamp]
                      have hn : nst.nextTypeStamp = (decClock decoded).nextTypeStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.val newEnv) next
                      simp only [decClock] at key ⊢
                      rw [key.1 hn k]
                      simp only [denv]
                      try simp
                    ·
                      have hns : nst.nextExnStamp = s.nextExnStamp := by
                        dsimp only at heq
                        omega
                      have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                        have h := doEvalResExnStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoExnDecs (decClock decoded) evalEnv decs nst (.val newEnv)
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextExnStamp = s.nextExnStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.2 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResExnStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockExnStamp]
                      have hn : nst.nextExnStamp = (decClock decoded).nextExnStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.val newEnv) next
                      simp only [decClock] at key ⊢
                      rw [key.2 hn k]
                      simp only [denv]
                      try simp
              | err error =>
                by_cases zero : decoded.clock = 0
                · rw [ite_eq_left zero] at hrun
                  simp only [timeoutError, Prod.mk.injEq] at hrun
                  obtain ⟨rfl, rfl⟩ := hrun
                  refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                  ·
                    have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                    have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                      have h := doEvalResTypeStamp (β := Value) values.reverse m
                      rw [dec] at h
                      simpa using h
                    have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
                    rw [argsIH _ (.val values) h1 |>.1 hm k]
                    dsimp only
                    rw [fixClockDoEvalRes]
                    try rw [doEvalResTypeStampEq, dec]
                    try dsimp only
                    rw [ite_eq_left zero]
                    try simp only [timeoutError]
                  ·
                    have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                    have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                      have h := doEvalResExnStamp (β := Value) values.reverse m
                      rw [dec] at h
                      simpa using h
                    have hm : m.nextExnStamp = s.nextExnStamp := by omega
                    rw [argsIH _ (.val values) h1 |>.2 hm k]
                    dsimp only
                    rw [fixClockDoEvalRes]
                    try rw [doEvalResExnStampEq, dec]
                    try dsimp only
                    rw [ite_eq_left zero]
                    try simp only [timeoutError]
                · rw [ite_eq_right zero] at hrun
                  cases error with
                  | abort a =>
                    simp only [Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                    ·
                      have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                        have h := doEvalResTypeStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoTypeDecs (decClock decoded) evalEnv decs nst
                        (.err (.abort a))
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.1 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResTypeStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockTypeStamp]
                      have hn : nst.nextTypeStamp = (decClock decoded).nextTypeStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.err (.abort a)) next
                      simp only [decClock] at key ⊢
                      rw [key.1 hn k]
                      try simp
                    ·
                      have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                        have h := doEvalResExnStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoExnDecs (decClock decoded) evalEnv decs nst
                        (.err (.abort a))
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextExnStamp = s.nextExnStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.2 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResExnStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockExnStamp]
                      have hn : nst.nextExnStamp = (decClock decoded).nextExnStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.err (.abort a)) next
                      simp only [decClock] at key ⊢
                      rw [key.2 hn k]
                      try simp
                  | raise v =>
                    simp only [Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨fun heq k => ?_, fun heq k => ?_⟩
                    ·
                      have hns : nst.nextTypeStamp = s.nextTypeStamp := by
                        dsimp only at heq
                        omega
                      have h1' := stampMonoTypeExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextTypeStamp = m.nextTypeStamp := by
                        have h := doEvalResTypeStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoTypeDecs (decClock decoded) evalEnv decs nst
                        (.err (.raise v))
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextTypeStamp = s.nextTypeStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.1 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResTypeStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockTypeStamp]
                      have hn : nst.nextTypeStamp = (decClock decoded).nextTypeStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.err (.raise v)) next
                      simp only [decClock] at key ⊢
                      rw [key.1 hn k]
                      try simp
                    ·
                      have hns : nst.nextExnStamp = s.nextExnStamp := by
                        dsimp only at heq
                        omega
                      have h1' := stampMonoExnExp s env args.reverse m (.val values) h1
                      have h2 : decoded.nextExnStamp = m.nextExnStamp := by
                        have h := doEvalResExnStamp (β := Value) values.reverse m
                        rw [dec] at h
                        simpa using h
                      have h3 := stampMonoExnDecs (decClock decoded) evalEnv decs nst
                        (.err (.raise v))
                        next
                      dsimp only [decClock] at h3
                      have hm : m.nextExnStamp = s.nextExnStamp := by omega
                      rw [argsIH _ (.val values) h1 |>.2 hm k]
                      dsimp only
                      rw [fixClockDoEvalRes]
                      rw [doEvalResExnStampEq, dec]
                      dsimp only
                      rw [ite_eq_right zero]
                      rw [fixClockEvaluateDecs]
                      rw [decClockExnStamp]
                      have hn : nst.nextExnStamp = (decClock decoded).nextExnStamp := by
                        dsimp only [decClock]
                        omega
                      have key := evalOpIH m (.val values) values decoded (.val (evalEnv, decs))
                        (evalEnv, decs)
                        evalEnv decs ⟨h1, rfl, cls, dec, rfl, rfl, zero⟩ nst (.err (.raise v)) next
                      simp only [decClock] at key ⊢
                      rw [key.2 hn k]
                      try simp
      | simple =>
        simp only [cls] at hrun ⊢
        cases app : doApp (m.refs, m.ffi) op values.reverse with
        | none =>
          simp only [app, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [argsIH _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [app, typeError]
          · rw [argsIH _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [app, typeError]
        | some pair =>
          obtain ⟨⟨refs, ffi⟩, r⟩ := pair
          simp only [app, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨fun heq k => ?_, fun heq k => ?_⟩
          · rw [argsIH _ (.val values) h1 |>.1 heq k]
            dsimp only
            simp only [app]
          · rw [argsIH _ (.val values) h1 |>.2 heq k]
            dsimp only
            simp only [app]

/-- The next type and exception stamps of the starting state determine the
corresponding stamps of the final state, for expressions, pattern matches and
declarations. Evaluation inherits the rational-cut assumption (SOUNDNESS item 8). -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_set_next_stamps"]
theorem evaluateSetNextStamps {σ : Type} :
    (∀ (s : State σ) (env : SemEnv Value) (xs : List AstHOL.Exp), StampExpsAt s env xs) ∧
    (∀ (s : State σ) (env : SemEnv Value) (v : Value) (pes : List (Pat × AstHOL.Exp))
      (errv : Value), StampMatchAt s env v pes errv) ∧
    (∀ (s : State σ) (env : SemEnv Value) (ds : List Dec), StampDecsAt s env ds) := by
  apply fullEvaluateInd StampExpsAt StampMatchAt StampDecsAt
  exact ⟨stampSetExpsNil, stampSetExpsCons, stampSetLit,
    stampSetRaise, stampSetHandle, stampSetCon,
    stampSetVar, stampSetFn, stampSetApp,
    stampSetLog, stampSetIf, stampSetMat,
    stampSetLet, stampSetLetrec, stampSetTannot,
    stampSetLannot, stampSetMatchNil, stampSetMatchCons,
    stampSetDecsNil, stampSetDecsCons, stampSetDlet,
    stampSetDletrec, stampSetDtype, stampSetDtabbrev,
    stampSetDenv, stampSetDexn, stampSetDmod,
    stampSetDlocal⟩
