module

public import Flapjack.EvaluateProps.DoApp
public import Flapjack.EvaluateHOL.Induction

@[expose] public section

/-! History irrelevance for the source evaluator. Replacing only the FFI event
log of the initial state shifts only the event log of the result, by the run's
new events appended to the replacement prefix. Evaluation inherits the
rational-cut assumption (SOUNDNESS item 8). -/
namespace Flapjack.EvaluateProps
open Flapjack.EvaluateHOL Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.AstHOL

/-- Flapjack helper rendering HOL's `s with ffi := s.ffi with io_events := l`. -/
def replayState {σ : Type} (s : State σ) (l : List HolIoEvent) : State σ :=
  { s with ffi := { s.ffi with ioEvents := l } }

private theorem typeErrorExps {σ : Type} (st : State σ) :
    typeError (α := List Value) st = (st, .err (.abort .typeError)) := rfl

private theorem typeErrorDecs {σ : Type} (st : State σ) :
    typeError (α := SemEnv Value) st = (st, .err (.abort .typeError)) := rfl

private theorem decClockReplay {σ : Type} (s : State σ) (l : List HolIoEvent) :
    decClock (replayState s l) = replayState (decClock s) l := rfl

private theorem doApp_replay {σ : Type} (refs : Store Value) (ffi : HolFfiState σ)
    (op : Op) (args : List Value) (refs' : Store Value) (ffi' : HolFfiState σ)
    (res : Result Value Value)
    (h : doApp (refs, ffi) op args = some ((refs', ffi'), res)) :
    ∃ newIo : List HolIoEvent,
      ffi'.ioEvents = ffi.ioEvents ++ newIo ∧
      ∀ l : List HolIoEvent,
        doApp (refs, { ffi with ioEvents := l }) op args =
          some ((refs', { ffi' with ioEvents := l ++ newIo }), res) := by
  obtain ⟨newIo, hnew⟩ := doApp_ffi_mono refs ffi op args refs' ffi' res h
  refine ⟨newIo, hnew, ?_⟩
  intro l
  rw [doApp_some_ffi_same_oracle_state refs ffi op args refs' ffi' res l h]
  have hdrop : ffi'.ioEvents.drop ffi.ioEvents.length = newIo := by
    rw [hnew]
    simp
  rw [hdrop]

private theorem doEvalResReplay {σ β : Type} (values : List Value) (st decoded : State σ)
    (res : Result (SemEnv Value × List Dec) β) (l : List HolIoEvent)
    (h : doEvalRes (β := β) values st = (decoded, res)) :
    doEvalRes values (replayState st l) = (replayState decoded l, res) := by
  cases hdo : doEval values st.evalState with
  | none =>
    simp only [doEvalRes, hdo, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [doEvalRes, replayState, hdo]
  | some output =>
    obtain ⟨env, decs, evalState⟩ := output
    simp only [doEvalRes, hdo, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [doEvalRes, replayState, hdo]

private theorem doEvalResFfi {σ β : Type} (values : List Value) (st decoded : State σ)
    (res : Result (SemEnv Value × List Dec) β)
    (h : doEvalRes (β := β) values st = (decoded, res)) : decoded.ffi = st.ffi := by
  cases hdo : doEval values st.evalState with
  | none =>
    simp only [doEvalRes, hdo, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  | some output =>
    obtain ⟨env, decs, evalState⟩ := output
    simp only [doEvalRes, hdo, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl

private def HistoryExpsAt {σ : Type} (s : State σ) (env : SemEnv Value)
    (es : List AstHOL.Exp) : Prop :=
  ∀ (s' : State σ) (r : Result (List Value) Value),
    evaluate s env es = (s', r) →
    ∃ newIo : List HolIoEvent,
      s'.ffi.ioEvents = s.ffi.ioEvents ++ newIo ∧
      ∀ l : List HolIoEvent,
        evaluate (replayState s l) env es = (replayState s' (l ++ newIo), r)

private def HistoryMatchAt {σ : Type} (s : State σ) (env : SemEnv Value)
    (value : Value) (clauses : List (Pat × AstHOL.Exp)) (errValue : Value) : Prop :=
  ∀ (s' : State σ) (r : Result (List Value) Value),
    evaluateMatch s env value clauses errValue = (s', r) →
    ∃ newIo : List HolIoEvent,
      s'.ffi.ioEvents = s.ffi.ioEvents ++ newIo ∧
      ∀ l : List HolIoEvent,
        evaluateMatch (replayState s l) env value clauses errValue =
          (replayState s' (l ++ newIo), r)

private def HistoryDecsAt {σ : Type} (s : State σ) (env : SemEnv Value)
    (ds : List Dec) : Prop :=
  ∀ (s' : State σ) (r : Result (SemEnv Value) Value),
    evaluateDecs s env ds = (s', r) →
    ∃ newIo : List HolIoEvent,
      s'.ffi.ioEvents = s.ffi.ioEvents ++ newIo ∧
      ∀ l : List HolIoEvent,
        evaluateDecs (replayState s l) env ds = (replayState s' (l ++ newIo), r)

private theorem historyExpsNil {σ : Type} (s : State σ) (env : SemEnv Value) :
    HistoryExpsAt s env [] := by
  intro s' r hrun
  simp only [evaluate] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluate, replayState, List.append_nil]

private theorem historyLit {σ : Type} (s : State σ) (env : SemEnv Value) (lit : Lit) :
    HistoryExpsAt s env [.lit lit] := by
  intro s' r hrun
  simp only [evaluate] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluate, replayState, List.append_nil]

private theorem historyFn {σ : Type} (s : State σ) (env : SemEnv Value) (name : VarN)
    (body : AstHOL.Exp) : HistoryExpsAt s env [.fn name body] := by
  intro s' r hrun
  simp only [evaluate] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluate, replayState, List.append_nil]

private theorem historyMatchNil {σ : Type} (s : State σ) (env : SemEnv Value)
    (value err : Value) : HistoryMatchAt s env value [] err := by
  intro s' r hrun
  simp only [evaluateMatch] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluateMatch, replayState, List.append_nil]

private theorem historyDecsNil {σ : Type} (s : State σ) (env : SemEnv Value) :
    HistoryDecsAt s env [] := by
  intro s' r hrun
  simp only [evaluateDecs] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluateDecs, replayState, List.append_nil]

private theorem historyTannot {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (typ : AstT) (ih : HistoryExpsAt s env [expr]) :
    HistoryExpsAt s env [.tannot expr typ] := by
  intro s' r hrun
  simp only [evaluate] at hrun ⊢
  exact ih s' r hrun

private theorem historyLannot {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (loc : Flapjack.Misc.Location.Locs)
    (ih : HistoryExpsAt s env [expr]) : HistoryExpsAt s env [.lannot expr loc] := by
  intro s' r hrun
  simp only [evaluate] at hrun ⊢
  exact ih s' r hrun

private theorem historyRaise {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (ih : HistoryExpsAt s env [expr]) :
    HistoryExpsAt s env [.raise expr] := by
  intro s' r hrun
  simp only [evaluate] at hrun
  cases subRun : evaluate s env [expr] with
  | mk middle result =>
    cases result with
    | err error =>
      simp only [subRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := ih middle (.err error) subRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      simp only [evaluate]
      rw [hrep l]
    | val values =>
      simp only [subRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := ih middle (.val values) subRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      simp only [evaluate]
      rw [hrep l]

private theorem historyVar {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : Ident ModN VarN) : HistoryExpsAt s env [.var name] := by
  intro s' r hrun
  cases lookup : nsLookup env.v name with
  | none =>
    simp only [evaluate, lookup, typeError, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp only [evaluate, lookup, typeError, replayState, List.append_nil]
  | some value =>
    simp only [evaluate, lookup, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp only [evaluate, lookup, replayState, List.append_nil]

private theorem historyDtabbrev {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (vars : List TvarN) (name : TypeN) (typ : AstT) :
    HistoryDecsAt s env [.dtabbrev loc vars name typ] := by
  intro s' r hrun
  simp only [evaluateDecs] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluateDecs, replayState, List.append_nil]

private theorem historyDexn {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (name : ConN) (types : List AstT) :
    HistoryDecsAt s env [.dexn loc name types] := by
  intro s' r hrun
  simp only [evaluateDecs] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  refine ⟨[], by simp, ?_⟩
  intro l
  simp only [evaluateDecs, replayState, List.append_nil]

private theorem historyDtype {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (types : TypeDef) :
    HistoryDecsAt s env [.dtype loc types] := by
  intro s' r hrun
  cases check : types.all checkDupCtors
  all_goals simp [evaluateDecs, check, typeError] at hrun
  all_goals obtain ⟨rfl, rfl⟩ := hrun
  · refine ⟨[], by simp, ?_⟩
    intro l
    simp [evaluateDecs, check, typeError, replayState, List.append_nil]
  · refine ⟨[], by simp, ?_⟩
    intro l
    simp [evaluateDecs, check, replayState, List.append_nil]

private theorem historyDletrec {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (funs : List (VarN × VarN × AstHOL.Exp)) :
    HistoryDecsAt s env [.dletrec loc funs] := by
  intro s' r hrun
  cases check : (decide (funs.map fun (name, _, _) => name).Nodup &&
      funs.all (fun (_, _, expr) => everyExp (oneConCheck env.c) expr))
  all_goals simp [evaluateDecs, check, typeError] at hrun
  all_goals obtain ⟨rfl, rfl⟩ := hrun
  · refine ⟨[], by simp, ?_⟩
    intro l
    simp [evaluateDecs, check, typeError, replayState, List.append_nil]
  · refine ⟨[], by simp, ?_⟩
    intro l
    simp [evaluateDecs, check, replayState, List.append_nil]

private theorem historyDenv {σ : Type} (s : State σ) (env : SemEnv Value) (name : VarN) :
    HistoryDecsAt s env [.denv name] := by
  intro s' r hrun
  cases envRun : declareEnv s.evalState env with
  | none =>
    simp [evaluateDecs, envRun, typeError] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp [evaluateDecs, envRun, typeError, replayState, List.append_nil]
  | some pair =>
    obtain ⟨value, evalState⟩ := pair
    simp [evaluateDecs, envRun] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp [evaluateDecs, envRun, replayState, List.append_nil]

private theorem historyLetrec {σ : Type} (s : State σ) (env : SemEnv Value)
    (funs : List (VarN × VarN × AstHOL.Exp)) (body : AstHOL.Exp)
    (ih : (funs.map fun (name, _, _) => name).Nodup →
      HistoryExpsAt s { env with v := buildRecEnv funs env env.v } [body]) :
    HistoryExpsAt s env [.letrec funs body] := by
  intro s' r hrun
  by_cases distinct : (funs.map fun (name, _, _) => name).Nodup
  · simp only [evaluate, distinct, ↓reduceIte] at hrun
    obtain ⟨newIo, hnew, hrep⟩ := ih distinct s' r hrun
    refine ⟨newIo, hnew, ?_⟩
    intro l
    simp only [evaluate, distinct, ↓reduceIte]
    exact hrep l
  · simp only [evaluate, distinct, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp only [evaluate, distinct, ↓reduceIte]
    rw [typeErrorExps]
    simp [replayState, List.append_nil]

private theorem historyCon {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : Option (Ident ModN ConN)) (args : List AstHOL.Exp)
    (ih : doConCheck env.c name args.length = true → HistoryExpsAt s env args.reverse) :
    HistoryExpsAt s env [.con name args] := by
  intro s' r hrun
  by_cases check : doConCheck env.c name args.length = true
  · simp only [evaluate, check, ↓reduceIte] at hrun
    cases argsRun : evaluate s env args.reverse with
    | mk middle result =>
      cases result with
      | err error =>
        rw [argsRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨newIo, hnew, hrep⟩ := ih check middle (.err error) argsRun
        refine ⟨newIo, hnew, ?_⟩
        intro l
        simp only [evaluate, check, ↓reduceIte]
        rw [hrep l]
      | val values =>
        rw [argsRun] at hrun
        simp only [] at hrun
        obtain ⟨newIo, hnew, hrep⟩ := ih check middle (.val values) argsRun
        cases built : buildConv env.c name values.reverse with
        | none =>
          simp only [built, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo, hnew, ?_⟩
          intro l
          simp only [evaluate, check, ↓reduceIte]
          rw [hrep l]
          simp only [built, typeErrorExps, replayState]
        | some value =>
          rw [built, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo, hnew, ?_⟩
          intro l
          simp only [evaluate, check, ↓reduceIte]
          rw [hrep l]
          simp only [built, replayState]
  · simp only [evaluate, check, typeError] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp only [evaluate, check, Bool.false_eq_true, ↓reduceIte]
    rw [typeErrorExps]
    simp [replayState, List.append_nil]

private theorem historyIf {σ : Type} (s : State σ) (env : SemEnv Value)
    (cond yes no : AstHOL.Exp)
    (ih : (∀ middle outcome values branch, evaluate s env [cond] = (middle, outcome) ∧
      outcome = .val values ∧ doIf (headValue values) yes no = some branch →
      HistoryExpsAt middle env [branch]) ∧ HistoryExpsAt s env [cond]) :
    HistoryExpsAt s env [.if_ cond yes no] := by
  obtain ⟨branchIH, condIH⟩ := ih
  intro s' r hrun
  rw [evaluate, (fixClockEvaluate s env [cond] []).1] at hrun
  cases condRun : evaluate s env [cond] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [condRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := condIH middle (.err error) condRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluate, (fixClockEvaluate _ _ [cond] []).1, hrep l]
    | val values =>
      rw [condRun] at hrun
      simp only [] at hrun
      obtain ⟨newIo1, hnew1, hrep1⟩ := condIH middle (.val values) condRun
      cases hif : doIf (headValue values) yes no with
      | none =>
        rw [hif] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨newIo1, hnew1, ?_⟩
        intro l
        rw [evaluate, (fixClockEvaluate _ _ [cond] []).1, hrep1 l]
        simp only []
        rw [hif]
        simp only [typeErrorExps, replayState]
      | some branch =>
        rw [hif] at hrun
        simp only [] at hrun
        cases branchRun : evaluate middle env [branch] with
        | mk last branchResult =>
          rw [branchRun, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨newIo2, hnew2, hrep2⟩ :=
            branchIH middle (.val values) values branch ⟨condRun, rfl, hif⟩ last branchResult
            branchRun
          refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
          · rw [hnew2, hnew1, List.append_assoc]
          · intro l
            rw [evaluate, (fixClockEvaluate _ _ [cond] []).1, hrep1 l]
            simp only []
            rw [hif]
            simp only []
            rw [hrep2 (l ++ newIo1)]
            simp [replayState, List.append_assoc]

private theorem historyLog {σ : Type} (s : State σ) (env : SemEnv Value)
    (op : Lop) (first second : AstHOL.Exp)
    (ih : (∀ middle outcome values selection branch, evaluate s env [first] = (middle, outcome) ∧
      outcome = .val values ∧ doLog op (headValue values) second = some selection ∧
      selection = .exp branch →
      HistoryExpsAt middle env [branch]) ∧ HistoryExpsAt s env [first]) :
    HistoryExpsAt s env [.log op first second] := by
  obtain ⟨branchIH, firstIH⟩ := ih
  intro s' r hrun
  rw [evaluate, (fixClockEvaluate s env [first] []).1] at hrun
  cases firstRun : evaluate s env [first] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [firstRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := firstIH middle (.err error) firstRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluate, (fixClockEvaluate _ _ [first] []).1, hrep l]
    | val values =>
      rw [firstRun] at hrun
      simp only [] at hrun
      obtain ⟨newIo1, hnew1, hrep1⟩ := firstIH middle (.val values) firstRun
      cases hlog : doLog op (headValue values) second with
      | none =>
        rw [hlog] at hrun
        simp only [] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨newIo1, hnew1, ?_⟩
        intro l
        rw [evaluate, (fixClockEvaluate _ _ [first] []).1, hrep1 l]
        simp only []
        rw [hlog]
        simp only [typeErrorExps, replayState]
      | some selection =>
        cases selection with
        | val v =>
          rw [hlog] at hrun
          simp only [] at hrun
          rw [Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo1, hnew1, ?_⟩
          intro l
          rw [evaluate, (fixClockEvaluate _ _ [first] []).1, hrep1 l]
          simp only []
          rw [hlog]
        | exp branch =>
          rw [hlog] at hrun
          simp only [] at hrun
          cases branchRun : evaluate middle env [branch] with
          | mk last branchResult =>
            rw [branchRun, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            obtain ⟨newIo2, hnew2, hrep2⟩ :=
              branchIH middle (.val values) values (.exp branch) branch
                ⟨firstRun, rfl, hlog, rfl⟩ last branchResult branchRun
            refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
            · rw [hnew2, hnew1, List.append_assoc]
            · intro l
              rw [evaluate, (fixClockEvaluate _ _ [first] []).1, hrep1 l]
              simp only []
              rw [hlog]
              simp only []
              rw [hrep2 (l ++ newIo1)]
              simp [replayState, List.append_assoc]

private theorem historyMat {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp))
    (ih : (∀ middle outcome values, evaluate s env [expr] = (middle, outcome) ∧
      outcome = .val values ∧
      canPmatchAll env.c middle.refs (rows.map Prod.fst) (headValue values) = true →
      HistoryMatchAt middle env (headValue values) rows bindExnV) ∧
      HistoryExpsAt s env [expr]) : HistoryExpsAt s env [.mat expr rows] := by
  obtain ⟨matchIH, exprIH⟩ := ih
  intro s' r hrun
  rw [evaluate, (fixClockEvaluate s env [expr] []).1] at hrun
  cases exprRun : evaluate s env [expr] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [exprRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := exprIH middle (.err error) exprRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep l]
    | val values =>
      rw [exprRun] at hrun
      simp only [] at hrun
      obtain ⟨newIo1, hnew1, hrep1⟩ := exprIH middle (.val values) exprRun
      cases hcheck : canPmatchAll env.c middle.refs (rows.map Prod.fst) (headValue values) with
      | false =>
        simp only [hcheck, Bool.false_eq_true, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        refine ⟨newIo1, hnew1, ?_⟩
        intro l
        rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep1 l]
        simp only []
        have hcan : canPmatchAll env.c (replayState middle (l ++ newIo1)).refs
            (rows.map Prod.fst) (headValue values) = false := hcheck
        rw [hcan]
        simp only [Bool.false_eq_true, ↓reduceIte, typeErrorExps, replayState]
      | true =>
        simp only [hcheck, ↓reduceIte] at hrun
        cases matchRun : evaluateMatch middle env (headValue values) rows bindExnV with
        | mk last matchResult =>
          rw [matchRun, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨newIo2, hnew2, hrep2⟩ :=
            matchIH middle (.val values) values ⟨exprRun, rfl, hcheck⟩ last matchResult matchRun
          refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
          · rw [hnew2, hnew1, List.append_assoc]
          · intro l
            rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep1 l]
            simp only []
            have hcan : canPmatchAll env.c (replayState middle (l ++ newIo1)).refs
                (rows.map Prod.fst) (headValue values) = true := hcheck
            rw [hcan]
            simp only [↓reduceIte]
            rw [hrep2 (l ++ newIo1)]
            simp [replayState, List.append_assoc]

private theorem historyHandle {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp))
    (ih : (∀ middle outcome err value, evaluate s env [expr] = (middle, outcome) ∧
      outcome = .err err ∧ err = .raise value ∧
      canPmatchAll env.c middle.refs (rows.map Prod.fst) value = true →
      HistoryMatchAt middle env value rows value) ∧ HistoryExpsAt s env [expr]) :
    HistoryExpsAt s env [.handle expr rows] := by
  obtain ⟨matchIH, exprIH⟩ := ih
  intro s' r hrun
  rw [evaluate, (fixClockEvaluate s env [expr] []).1] at hrun
  cases exprRun : evaluate s env [expr] with
  | mk middle result =>
    cases result with
    | val values =>
      rw [exprRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := exprIH middle (.val values) exprRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep l]
    | err error =>
      cases error with
      | abort err =>
        rw [exprRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨newIo, hnew, hrep⟩ := exprIH middle (.err (.abort err)) exprRun
        refine ⟨newIo, hnew, ?_⟩
        intro l
        rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep l]
      | raise value =>
        rw [exprRun] at hrun
        simp only [] at hrun
        obtain ⟨newIo1, hnew1, hrep1⟩ := exprIH middle (.err (.raise value)) exprRun
        cases hcheck : canPmatchAll env.c middle.refs (rows.map Prod.fst) value with
        | false =>
          simp only [hcheck, Bool.false_eq_true, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo1, hnew1, ?_⟩
          intro l
          rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep1 l]
          simp only []
          have hcan : canPmatchAll env.c (replayState middle (l ++ newIo1)).refs
              (rows.map Prod.fst) value = false := hcheck
          rw [hcan]
          simp only [Bool.false_eq_true, ↓reduceIte, typeErrorExps, replayState]
        | true =>
          simp only [hcheck, ↓reduceIte] at hrun
          cases matchRun : evaluateMatch middle env value rows value with
          | mk last matchResult =>
            rw [matchRun, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            obtain ⟨newIo2, hnew2, hrep2⟩ :=
              matchIH middle (.err (.raise value)) (.raise value) value
                ⟨exprRun, rfl, rfl, hcheck⟩ last matchResult matchRun
            refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
            · rw [hnew2, hnew1, List.append_assoc]
            · intro l
              rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, hrep1 l]
              simp only []
              have hcan : canPmatchAll env.c (replayState middle (l ++ newIo1)).refs
                  (rows.map Prod.fst) value = true := hcheck
              rw [hcan]
              simp only [↓reduceIte]
              rw [hrep2 (l ++ newIo1)]
              simp [replayState, List.append_assoc]

private theorem historyLet {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : Option VarN) (bound body : AstHOL.Exp)
    (ih : (∀ middle outcome values, evaluate s env [bound] = (middle, outcome) ∧
      outcome = .val values →
      HistoryExpsAt middle { env with v := nsOptBind name (headValue values) env.v } [body]) ∧
      HistoryExpsAt s env [bound]) : HistoryExpsAt s env [.let_ name bound body] := by
  obtain ⟨bodyIH, boundIH⟩ := ih
  intro s' r hrun
  rw [evaluate, (fixClockEvaluate s env [bound] []).1] at hrun
  cases boundRun : evaluate s env [bound] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [boundRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := boundIH middle (.err error) boundRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluate, (fixClockEvaluate _ _ [bound] []).1, hrep l]
    | val values =>
      rw [boundRun] at hrun
      simp only [] at hrun
      obtain ⟨newIo1, hnew1, hrep1⟩ := boundIH middle (.val values) boundRun
      cases bodyRun : evaluate middle { env with v := nsOptBind name (headValue values) env.v }
          [body] with
      | mk last bodyResult =>
        rw [bodyRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨newIo2, hnew2, hrep2⟩ :=
          bodyIH middle (.val values) values ⟨boundRun, rfl⟩ last bodyResult bodyRun
        refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
        · rw [hnew2, hnew1, List.append_assoc]
        · intro l
          rw [evaluate, (fixClockEvaluate _ _ [bound] []).1, hrep1 l]
          simp only []
          rw [hrep2 (l ++ newIo1)]
          simp [List.append_assoc]

private theorem historyExpsCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (first second : AstHOL.Exp) (rest : List AstHOL.Exp)
    (ih : (∀ middle outcome values, evaluate s env [first] = (middle, outcome) ∧
      outcome = .val values → HistoryExpsAt middle env (second :: rest)) ∧
      HistoryExpsAt s env [first]) :
    HistoryExpsAt s env (first :: second :: rest) := by
  obtain ⟨tailIH, firstIH⟩ := ih
  intro s' r hrun
  rw [evaluateConsSource] at hrun
  cases h1 : evaluate s env [first] with
  | mk middle r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := firstIH middle (.err error) h1
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateConsSource, hrep l]
    | val values =>
      simp only [h1] at hrun
      cases h2 : evaluate middle env (second :: rest) with
      | mk s2 r2 =>
        cases r2 with
        | err error =>
          simp only [h2, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨newIo1, hnew1, hrep1⟩ := firstIH middle (.val values) h1
          obtain ⟨newIo2, hnew2, hrep2⟩ :=
            tailIH middle (.val values) values ⟨h1, rfl⟩ s2 (.err error) h2
          refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
          · rw [hnew2, hnew1, List.append_assoc]
          · intro l
            rw [evaluateConsSource, hrep1 l]
            simp only []
            rw [hrep2 (l ++ newIo1)]
            simp [List.append_assoc]
        | val tail =>
          simp only [h2, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨newIo1, hnew1, hrep1⟩ := firstIH middle (.val values) h1
          obtain ⟨newIo2, hnew2, hrep2⟩ :=
            tailIH middle (.val values) values ⟨h1, rfl⟩ s2 (.val tail) h2
          refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
          · rw [hnew2, hnew1, List.append_assoc]
          · intro l
            rw [evaluateConsSource, hrep1 l]
            simp only []
            rw [hrep2 (l ++ newIo1)]
            simp [List.append_assoc]

private theorem historyMatchCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (x : Value) (pat : Pat) (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp))
    (err : Value)
    (ih : (∀ bindings, (patBindings pat).Nodup ∧ pmatch env.c s.refs pat x [] = .match bindings →
      HistoryExpsAt s { env with v := nsAppend (alistToNs bindings) env.v } [expr]) ∧
      ((patBindings pat).Nodup ∧ pmatch env.c s.refs pat x [] = .noMatch →
        HistoryMatchAt s env x rows err)) :
    HistoryMatchAt s env x ((pat, expr) :: rows) err := by
  obtain ⟨bodyIH, restIH⟩ := ih
  intro s' r hrun
  by_cases distinct : (patBindings pat).Nodup
  · simp only [evaluateMatch, distinct, ↓reduceIte] at hrun
    cases matched : pmatch env.c s.refs pat x [] with
    | noMatch =>
      rw [matched] at hrun
      obtain ⟨newIo, hnew, hrep⟩ := restIH ⟨distinct, matched⟩ s' r hrun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateMatch]
      simp only [distinct, ↓reduceIte, replayState]
      rw [matched]
      simp only []
      exact hrep l
    | typeError =>
      simp only [matched, typeError, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨[], by simp, ?_⟩
      intro l
      rw [evaluateMatch]
      simp only [distinct, ↓reduceIte, replayState]
      rw [matched]
      simp only [typeErrorExps, List.append_nil]
    | «match» bindings =>
      rw [matched] at hrun
      obtain ⟨newIo, hnew, hrep⟩ := bodyIH bindings ⟨distinct, matched⟩ s' r hrun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateMatch]
      simp only [distinct, ↓reduceIte, replayState]
      rw [matched]
      simp only []
      exact hrep l
  · simp only [evaluateMatch, distinct, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    rw [evaluateMatch]
    simp only [distinct, ↓reduceIte]
    rw [typeErrorExps]
    simp [replayState, List.append_nil]

private theorem historyDmod {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : ModN) (decs : List Dec) (ih : HistoryDecsAt s env decs) :
    HistoryDecsAt s env [.dmod name decs] := by
  intro s' r hrun
  rw [evaluateDecs] at hrun
  cases innerRun : evaluateDecs s env decs with
  | mk middle result =>
    cases result with
    | err error =>
      simp only [innerRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := ih middle (.err error) innerRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateDecs, hrep l]
    | val inner =>
      simp only [innerRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := ih middle (.val inner) innerRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateDecs, hrep l]

private theorem historyDlet {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (pat : Pat) (expr : AstHOL.Exp)
    (ih : (patBindings pat).Nodup ∧ everyExp (oneConCheck env.c) expr = true →
      HistoryExpsAt s env [expr]) : HistoryDecsAt s env [.dlet loc pat expr] := by
  intro s' r hrun
  by_cases guard : (decide (patBindings pat).Nodup && everyExp (oneConCheck env.c) expr) = true
  · have parts : (patBindings pat).Nodup ∧ everyExp (oneConCheck env.c) expr = true := by
      simpa using guard
    simp only [evaluateDecs, guard, ↓reduceIte] at hrun
    cases subRun : evaluate s env [expr] with
    | mk middle result =>
      cases result with
      | err error =>
        simp only [subRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨newIo, hnew, hrep⟩ := ih parts middle (.err error) subRun
        refine ⟨newIo, hnew, ?_⟩
        intro l
        simp only [evaluateDecs, guard, ↓reduceIte]
        rw [hrep l]
      | val values =>
        rw [subRun] at hrun
        simp only [] at hrun
        obtain ⟨newIo, hnew, hrep⟩ := ih parts middle (.val values) subRun
        cases matched : pmatch env.c middle.refs pat (headValue values) [] with
        | noMatch =>
          rw [matched, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo, hnew, ?_⟩
          intro l
          simp only [evaluateDecs, guard, ↓reduceIte]
          rw [hrep l]
          simp only [replayState]
          rw [matched]
        | typeError =>
          simp only [matched, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo, hnew, ?_⟩
          intro l
          simp only [evaluateDecs, guard, ↓reduceIte]
          rw [hrep l]
          simp only [replayState]
          rw [matched]
          simp only [typeErrorDecs]
        | «match» bindings =>
          rw [matched, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨newIo, hnew, ?_⟩
          intro l
          simp only [evaluateDecs, guard, ↓reduceIte]
          rw [hrep l]
          simp only [replayState]
          rw [matched]
  · simp only [evaluateDecs, guard, typeError] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨[], by simp, ?_⟩
    intro l
    simp only [evaluateDecs, guard, Bool.false_eq_true, ↓reduceIte]
    rw [typeErrorDecs]
    simp [replayState, List.append_nil]

private theorem historyDecsCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (first second : Dec) (rest : List Dec)
    (ih : (∀ middle outcome inner, evaluateDecs s env [first] = (middle, outcome) ∧
      outcome = .val inner → HistoryDecsAt middle (extendDecEnv inner env) (second :: rest)) ∧
      HistoryDecsAt s env [first]) :
    HistoryDecsAt s env (first :: second :: rest) := by
  obtain ⟨tailIH, firstIH⟩ := ih
  intro s' r hrun
  rw [evaluateDecsConsSource] at hrun
  cases h1 : evaluateDecs s env [first] with
  | mk middle r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := firstIH middle (.err error) h1
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateDecsConsSource, hrep l]
    | val inner =>
      simp only [h1] at hrun
      cases h2 : evaluateDecs middle (extendDecEnv inner env) (second :: rest) with
      | mk last r2 =>
        simp only [h2, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨newIo1, hnew1, hrep1⟩ := firstIH middle (.val inner) h1
        obtain ⟨newIo2, hnew2, hrep2⟩ :=
          tailIH middle (.val inner) inner ⟨h1, rfl⟩ last r2 h2
        refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
        · rw [hnew2, hnew1, List.append_assoc]
        · intro l
          rw [evaluateDecsConsSource, hrep1 l]
          simp only []
          rw [hrep2 (l ++ newIo1)]
          simp [List.append_assoc]

private theorem historyDlocal {σ : Type} (s : State σ) (env : SemEnv Value)
    (locals decs : List Dec)
    (ih : (∀ middle outcome inner, evaluateDecs s env locals = (middle, outcome) ∧
      outcome = .val inner → HistoryDecsAt middle (extendDecEnv inner env) decs) ∧
      HistoryDecsAt s env locals) : HistoryDecsAt s env [.dlocal locals decs] := by
  obtain ⟨bodyIH, localsIH⟩ := ih
  intro s' r hrun
  rw [evaluateDecs, (fixClockEvaluate s env [] locals).2] at hrun
  cases localRun : evaluateDecs s env locals with
  | mk middle result =>
    cases result with
    | err error =>
      simp only [localRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := localsIH middle (.err error) localRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluateDecs, (fixClockEvaluate _ _ [] locals).2, hrep l]
    | val inner =>
      rw [localRun] at hrun
      simp only [] at hrun
      obtain ⟨newIo1, hnew1, hrep1⟩ := localsIH middle (.val inner) localRun
      cases bodyRun : evaluateDecs middle (extendDecEnv inner env) decs with
      | mk last bodyResult =>
        rw [bodyRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        obtain ⟨newIo2, hnew2, hrep2⟩ :=
          bodyIH middle (.val inner) inner ⟨localRun, rfl⟩ last bodyResult bodyRun
        refine ⟨newIo1 ++ newIo2, ?_, ?_⟩
        · rw [hnew2, hnew1, List.append_assoc]
        · intro l
          rw [evaluateDecs, (fixClockEvaluate _ _ [] locals).2, hrep1 l]
          simp only []
          rw [hrep2 (l ++ newIo1)]
          simp [List.append_assoc]

private theorem historyApp {σ : Type} (s : State σ) (env : SemEnv Value) (op : Op)
    (args : List AstHOL.Exp)
    (ih :
      (∀ middle outcome values pair callEnv body,
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .funApp ∧ doOpApp values.reverse = some pair ∧ pair = (callEnv, body) ∧
        middle.clock ≠ 0 → HistoryExpsAt (decClock middle) callEnv [body]) ∧
      (∀ middle outcome values decoded decodedResult pair evalEnv decs,
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .evalOp ∧
        doEvalRes (β := Value) values.reverse middle = (decoded, decodedResult) ∧
        decodedResult = .val pair ∧ pair = (evalEnv, decs) ∧ decoded.clock ≠ 0 →
        HistoryDecsAt (decClock decoded) evalEnv decs) ∧
      (∀ middle outcome values mode thunk pair callEnv body,
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .force ∧ destThunk values.reverse middle.refs = .isThunk mode thunk ∧
        mode = .notEvaluated ∧ doOpApp [thunk, .conv none []] = some pair ∧
        pair = (callEnv, body) ∧ middle.clock ≠ 0 →
        HistoryExpsAt (decClock middle) callEnv [body]) ∧
      HistoryExpsAt s env args.reverse) : HistoryExpsAt s env [.app op args] := by
  obtain ⟨callIH, evalIH, forceIH, argsIH⟩ := ih
  intro s' r hrun
  rw [evaluate, (fixClockEvaluate s env args.reverse []).1] at hrun
  cases argsRun : evaluate s env args.reverse with
  | mk middle argResult =>
    cases argResult with
    | err error =>
      rw [argsRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      obtain ⟨newIo, hnew, hrep⟩ := argsIH middle (.err error) argsRun
      refine ⟨newIo, hnew, ?_⟩
      intro l
      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep l]
    | val values =>
      rw [argsRun] at hrun
      simp only [] at hrun
      obtain ⟨new1, hnew1, hrep1⟩ := argsIH middle (.val values) argsRun
      cases opClass : getOpClass op with
      | simple =>
        rw [opClass] at hrun
        cases app : doApp (middle.refs, middle.ffi) op values.reverse with
        | none =>
          simp only [app, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨new1, hnew1, ?_⟩
          intro l
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
          simp only []
          rw [opClass]
          simp only [replayState]
          have appNone : doApp (middle.refs, { middle.ffi with ioEvents := l ++ new1 }) op
              values.reverse = none :=
            doApp_none_ffi middle.refs middle.ffi op values.reverse _ app
          rw [appNone, typeErrorExps]
        | some output =>
          obtain ⟨⟨refs, ffi⟩, result⟩ := output
          rw [app] at hrun
          simp only [] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          obtain ⟨new2, hnew2, hrep2⟩ :=
            doApp_replay middle.refs middle.ffi op values.reverse refs ffi result app
          refine ⟨new1 ++ new2, ?_, ?_⟩
          · rw [hnew2, hnew1, List.append_assoc]
          · intro l
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
            simp only []
            rw [opClass]
            simp only [replayState]
            rw [hrep2 (l ++ new1)]
            simp [List.append_assoc]
      | funApp =>
        rw [opClass] at hrun
        cases app : doOpApp values.reverse with
        | none =>
          simp only [app, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨new1, hnew1, ?_⟩
          intro l
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
          simp only []
          rw [opClass]
          simp only []
          rw [app]
          simp only [typeErrorExps, replayState]
        | some pair =>
          obtain ⟨callEnv, body⟩ := pair
          rw [app] at hrun
          by_cases zeroClock : middle.clock = 0
          · simp only [zeroClock, timeoutError] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨new1, hnew1, ?_⟩
            intro l
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
            simp only []
            rw [opClass]
            simp only []
            rw [app]
            simp only []
            simp only [zeroClock, ↓reduceIte, timeoutError, replayState]
          · simp only [zeroClock, ↓reduceIte] at hrun
            cases callRun : evaluate (decClock middle) callEnv [body] with
            | mk after callResult =>
              rw [callRun, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              obtain ⟨new2, hnew2, hrep2⟩ :=
                callIH middle (.val values) values (callEnv, body) callEnv body
                  ⟨argsRun, rfl, opClass, app, rfl, zeroClock⟩ after callResult callRun
              refine ⟨new1 ++ new2, ?_, ?_⟩
              · rw [hnew2]
                simp only [decClock]
                rw [hnew1, List.append_assoc]
              · intro l
                rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                simp only []
                rw [opClass]
                simp only []
                rw [app]
                simp only []
                have hclock : ¬((replayState middle (l ++ new1)).clock = 0) := zeroClock
                simp only [hclock, ↓reduceIte]
                rw [decClockReplay]
                rw [hrep2 (l ++ new1)]
                simp [replayState, List.append_assoc]
      | force =>
        rw [opClass] at hrun
        cases thunk : destThunk values.reverse middle.refs with
        | badRef =>
          simp only [thunk, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨new1, hnew1, ?_⟩
          intro l
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
          simp only []
          rw [opClass]
          simp only []
          have hrefs : (replayState middle (l ++ new1)).refs = middle.refs := rfl
          rw [hrefs, thunk]
          simp only [typeErrorExps, replayState]
        | notThunk =>
          simp only [thunk, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          refine ⟨new1, hnew1, ?_⟩
          intro l
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
          simp only []
          rw [opClass]
          simp only []
          have hrefs : (replayState middle (l ++ new1)).refs = middle.refs := rfl
          rw [hrefs, thunk]
          simp only [typeErrorExps, replayState]
        | isThunk mode value =>
          cases mode with
          | evaluated =>
            rw [thunk, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨new1, hnew1, ?_⟩
            intro l
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
            simp only []
            rw [opClass]
            simp only []
            have hrefs : (replayState middle (l ++ new1)).refs = middle.refs := rfl
            rw [hrefs, thunk]
          | notEvaluated =>
            rw [thunk] at hrun
            simp only [] at hrun
            cases app : doOpApp [value, .conv none []] with
            | none =>
              simp only [app, typeError, Prod.mk.injEq] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              refine ⟨new1, hnew1, ?_⟩
              intro l
              rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
              simp only []
              rw [opClass]
              simp only []
              have hrefs : (replayState middle (l ++ new1)).refs = middle.refs := rfl
              rw [hrefs, thunk]
              simp only []
              rw [app]
              simp only [typeErrorExps, replayState]
            | some pair =>
              obtain ⟨callEnv, body⟩ := pair
              rw [app] at hrun
              by_cases zeroClock : middle.clock = 0
              · simp only [zeroClock, timeoutError] at hrun
                obtain ⟨rfl, rfl⟩ := hrun
                refine ⟨new1, hnew1, ?_⟩
                intro l
                rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                simp only []
                rw [opClass]
                simp only []
                have hrefs : (replayState s' (l ++ new1)).refs = s'.refs := rfl
                rw [hrefs, thunk]
                simp only []
                rw [app]
                simp only []
                simp only [zeroClock, ↓reduceIte, timeoutError, replayState]
              · simp only [zeroClock, ↓reduceIte] at hrun
                cases callRun : evaluate (decClock middle) callEnv [body] with
                | mk after callResult =>
                  cases callResult with
                  | err error =>
                    rw [callRun, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    obtain ⟨new2, hnew2, hrep2⟩ :=
                      forceIH middle (.val values) values .notEvaluated value
                        (callEnv, body) callEnv body
                        ⟨argsRun, rfl, opClass, thunk, rfl, app, rfl, zeroClock⟩
                        after (.err error) callRun
                    refine ⟨new1 ++ new2, ?_, ?_⟩
                    · rw [hnew2]
                      simp only [decClock]
                      rw [hnew1, List.append_assoc]
                    · intro l
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                      simp only []
                      rw [opClass]
                      simp only []
                      have hrefs : (replayState middle (l ++ new1)).refs = middle.refs :=
                        rfl
                      rw [hrefs, thunk]
                      simp only []
                      rw [app]
                      simp only []
                      have hclock : ¬((replayState middle (l ++ new1)).clock = 0) :=
                        zeroClock
                      simp only [hclock, ↓reduceIte]
                      rw [decClockReplay]
                      rw [hrep2 (l ++ new1)]
                      simp [replayState, List.append_assoc]
                  | val newValues =>
                    rw [callRun] at hrun
                    simp only [] at hrun
                    obtain ⟨new2, hnew2, hrep2⟩ :=
                      forceIH middle (.val values) values .notEvaluated value
                        (callEnv, body) callEnv body
                        ⟨argsRun, rfl, opClass, thunk, rfl, app, rfl, zeroClock⟩
                        after (.val newValues) callRun
                    cases updated : updateThunk values.reverse after.refs newValues with
                    | none =>
                      simp only [updated, typeError, Prod.mk.injEq] at hrun
                      obtain ⟨rfl, rfl⟩ := hrun
                      refine ⟨new1 ++ new2, ?_, ?_⟩
                      · rw [hnew2]
                        simp only [decClock]
                        rw [hnew1, List.append_assoc]
                      · intro l
                        rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                        simp only []
                        rw [opClass]
                        simp only []
                        have hrefs : (replayState middle (l ++ new1)).refs = middle.refs :=
                          rfl
                        rw [hrefs, thunk]
                        simp only []
                        rw [app]
                        simp only []
                        have hclock : ¬((replayState middle (l ++ new1)).clock = 0) :=
                          zeroClock
                        simp only [hclock, ↓reduceIte]
                        rw [decClockReplay]
                        rw [hrep2 (l ++ new1)]
                        simp only []
                        have updatedReplay : updateThunk values.reverse
                            (replayState after (l ++ new1 ++ new2)).refs newValues = none :=
                          updated
                        rw [updatedReplay, typeErrorExps]
                        simp [replayState, List.append_assoc]
                    | some refs =>
                      rw [updated] at hrun
                      simp only [] at hrun
                      obtain ⟨rfl, rfl⟩ := hrun
                      refine ⟨new1 ++ new2, ?_, ?_⟩
                      · rw [hnew2]
                        simp only [decClock]
                        rw [hnew1, List.append_assoc]
                      · intro l
                        rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                        simp only []
                        rw [opClass]
                        simp only []
                        have hrefs : (replayState middle (l ++ new1)).refs = middle.refs :=
                          rfl
                        rw [hrefs, thunk]
                        simp only []
                        rw [app]
                        simp only []
                        have hclock : ¬((replayState middle (l ++ new1)).clock = 0) :=
                          zeroClock
                        simp only [hclock, ↓reduceIte]
                        rw [decClockReplay]
                        rw [hrep2 (l ++ new1)]
                        simp only []
                        have updatedReplay : updateThunk values.reverse
                            (replayState after (l ++ new1 ++ new2)).refs newValues =
                              some refs := updated
                        rw [updatedReplay]
                        simp [replayState, List.append_assoc]
      | evalOp =>
        rw [opClass] at hrun
        rw [fixClockDoEvalRes] at hrun
        cases evalRun : doEvalRes (β := Value) values.reverse middle with
        | mk decoded decodedResult =>
          have hdecFfi : decoded.ffi = middle.ffi :=
            doEvalResFfi values.reverse middle decoded decodedResult evalRun
          cases decodedResult with
          | err error =>
            rw [evalRun, Prod.mk.injEq] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            refine ⟨new1, ?_, ?_⟩
            · rw [hdecFfi, hnew1]
            · intro l
              rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
              simp only []
              rw [opClass]
              simp only []
              rw [fixClockDoEvalRes]
              rw [doEvalResReplay values.reverse middle decoded (.err error) (l ++ new1)
                evalRun]
          | val pair =>
            obtain ⟨evalEnv, decs⟩ := pair
            rw [evalRun] at hrun
            simp only [] at hrun
            by_cases zeroClock : decoded.clock = 0
            · simp only [zeroClock, timeoutError] at hrun
              obtain ⟨rfl, rfl⟩ := hrun
              refine ⟨new1, ?_, ?_⟩
              · rw [hdecFfi, hnew1]
              · intro l
                rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                simp only []
                rw [opClass]
                simp only []
                rw [fixClockDoEvalRes]
                rw [doEvalResReplay values.reverse middle s' (.val (evalEnv, decs))
                  (l ++ new1) evalRun]
                simp only [replayState]
                simp only [zeroClock, ↓reduceIte, timeoutError]
            · simp only [zeroClock, ↓reduceIte] at hrun
              rw [(fixClockEvaluate (decClock decoded) evalEnv [] decs).2] at hrun
              cases decsRun : evaluateDecs (decClock decoded) evalEnv decs with
              | mk next nextResult =>
                rw [decsRun] at hrun
                obtain ⟨new2, hnew2, hrep2⟩ :=
                  evalIH middle (.val values) values decoded (.val (evalEnv, decs))
                    (evalEnv, decs) evalEnv decs
                    ⟨argsRun, rfl, opClass, evalRun, rfl, rfl, zeroClock⟩
                    next nextResult decsRun
                cases nextResult with
                | val newEnv =>
                  simp only [] at hrun
                  cases declRun : declareEnv next.evalState (extendDecEnv newEnv evalEnv) with
                  | none =>
                    rw [declRun] at hrun
                    simp only [typeError, Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨new1 ++ new2, ?_, ?_⟩
                    · rw [hnew2]
                      simp only [decClock]
                      rw [hdecFfi, hnew1, List.append_assoc]
                    · intro l
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                      simp only []
                      rw [opClass]
                      simp only []
                      rw [fixClockDoEvalRes]
                      rw [doEvalResReplay values.reverse middle decoded
                        (.val (evalEnv, decs)) (l ++ new1) evalRun]
                      simp only []
                      have hclockNe : ¬((replayState decoded (l ++ new1)).clock = 0) :=
                        zeroClock
                      simp only [hclockNe, ↓reduceIte]
                      rw [decClockReplay]
                      rw [(fixClockEvaluate (replayState (decClock decoded) (l ++ new1))
                        evalEnv [] decs).2]
                      have hdecRunReplay : evaluateDecs
                          (replayState (decClock decoded) (l ++ new1)) evalEnv decs =
                            (replayState next (l ++ (new1 ++ new2)), .val newEnv) := by
                        rw [hrep2 (l ++ new1), List.append_assoc]
                      rw [hdecRunReplay]
                      have declReplay : declareEnv
                          (replayState next (l ++ (new1 ++ new2))).evalState
                          (extendDecEnv newEnv evalEnv) = none := declRun
                      simp only [declReplay]
                      rw [typeErrorExps]
                  | some declared =>
                    obtain ⟨value, evalState⟩ := declared
                    rw [declRun] at hrun
                    simp only [Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨new1 ++ new2, ?_, ?_⟩
                    · change next.ffi.ioEvents = s.ffi.ioEvents ++ (new1 ++ new2)
                      rw [hnew2]
                      simp only [decClock]
                      rw [hdecFfi, hnew1, List.append_assoc]
                    · intro l
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                      simp only []
                      rw [opClass]
                      simp only []
                      rw [fixClockDoEvalRes]
                      rw [doEvalResReplay values.reverse middle decoded
                        (.val (evalEnv, decs)) (l ++ new1) evalRun]
                      simp only []
                      have hclockNe : ¬((replayState decoded (l ++ new1)).clock = 0) :=
                        zeroClock
                      simp only [hclockNe, ↓reduceIte]
                      rw [decClockReplay]
                      rw [(fixClockEvaluate (replayState (decClock decoded) (l ++ new1))
                        evalEnv [] decs).2]
                      have hdecRunReplay : evaluateDecs
                          (replayState (decClock decoded) (l ++ new1)) evalEnv decs =
                            (replayState next (l ++ (new1 ++ new2)), .val newEnv) := by
                        rw [hrep2 (l ++ new1), List.append_assoc]
                      rw [hdecRunReplay]
                      have declReplay : declareEnv
                          (replayState next (l ++ (new1 ++ new2))).evalState
                          (extendDecEnv newEnv evalEnv) = some (value, evalState) := declRun
                      simp only [declReplay]
                      simp [replayState]
                | err error =>
                  cases error with
                  | abort err =>
                    simp only [] at hrun
                    simp only [Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨new1 ++ new2, ?_, ?_⟩
                    · rw [hnew2]
                      simp only [decClock]
                      rw [hdecFfi, hnew1, List.append_assoc]
                    · intro l
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                      simp only []
                      rw [opClass]
                      simp only []
                      rw [fixClockDoEvalRes]
                      rw [doEvalResReplay values.reverse middle decoded
                        (.val (evalEnv, decs)) (l ++ new1) evalRun]
                      simp only []
                      have hclockNe : ¬((replayState decoded (l ++ new1)).clock = 0) :=
                        zeroClock
                      simp only [hclockNe, ↓reduceIte]
                      rw [decClockReplay]
                      rw [(fixClockEvaluate (replayState (decClock decoded) (l ++ new1))
                        evalEnv [] decs).2]
                      have hdecRunReplay : evaluateDecs
                          (replayState (decClock decoded) (l ++ new1)) evalEnv decs =
                            (replayState next (l ++ (new1 ++ new2)), .err (.abort err)) := by
                        rw [hrep2 (l ++ new1), List.append_assoc]
                      rw [hdecRunReplay]
                  | raise value =>
                    simp only [] at hrun
                    simp only [Prod.mk.injEq] at hrun
                    obtain ⟨rfl, rfl⟩ := hrun
                    refine ⟨new1 ++ new2, ?_, ?_⟩
                    · change next.ffi.ioEvents = s.ffi.ioEvents ++ (new1 ++ new2)
                      rw [hnew2]
                      simp only [decClock]
                      rw [hdecFfi, hnew1, List.append_assoc]
                    · intro l
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, hrep1 l]
                      simp only []
                      rw [opClass]
                      simp only []
                      rw [fixClockDoEvalRes]
                      rw [doEvalResReplay values.reverse middle decoded
                        (.val (evalEnv, decs)) (l ++ new1) evalRun]
                      simp only []
                      have hclockNe : ¬((replayState decoded (l ++ new1)).clock = 0) :=
                        zeroClock
                      simp only [hclockNe, ↓reduceIte]
                      rw [decClockReplay]
                      rw [(fixClockEvaluate (replayState (decClock decoded) (l ++ new1))
                        evalEnv [] decs).2]
                      have hdecRunReplay : evaluateDecs
                          (replayState (decClock decoded) (l ++ new1)) evalEnv decs =
                            (replayState next (l ++ (new1 ++ new2)), .err (.raise value)) := by
                        rw [hrep2 (l ++ new1), List.append_assoc]
                      rw [hdecRunReplay]
                      simp [replayState]

/-- The three-part history irrelevance theorem. The proof follows HOL's
`full_evaluate_ind`. The port states one induction case per constructor.
Evaluation inherits reals_as_rational_cuts, see SOUNDNESS item 8.
Length note: HOL is 34 lines (1190-1223), the Lean file is 1470 lines including
the induction predicates and private constructor helpers (about 43x overall,
disclosed over 2x). -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_history_irrelevance"]
theorem evaluateHistoryIrrelevance {σ : Type} :
    (∀ (st : State σ) (env : SemEnv Value) (exp : List AstHOL.Exp)
      (st' : State σ) (res : Result (List Value) Value),
      evaluate st env exp = (st', res) →
      ∃ newIo : List HolIoEvent,
        st'.ffi.ioEvents = st.ffi.ioEvents ++ newIo ∧
        ∀ l : List HolIoEvent,
          evaluate { st with ffi := { st.ffi with ioEvents := l } } env exp =
            ({ st' with ffi := { st'.ffi with ioEvents := l ++ newIo } }, res)) ∧
    (∀ (st : State σ) (env : SemEnv Value) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (st' : State σ) (res : Result (List Value) Value),
      evaluateMatch st env v pes err_v = (st', res) →
      ∃ newIo : List HolIoEvent,
        st'.ffi.ioEvents = st.ffi.ioEvents ++ newIo ∧
        ∀ l : List HolIoEvent,
          evaluateMatch { st with ffi := { st.ffi with ioEvents := l } } env v pes err_v =
            ({ st' with ffi := { st'.ffi with ioEvents := l ++ newIo } }, res)) ∧
    (∀ (st : State σ) (env : SemEnv Value) (ds : List Dec)
      (st' : State σ) (res : Result (SemEnv Value) Value),
      evaluateDecs st env ds = (st', res) →
      ∃ newIo : List HolIoEvent,
        st'.ffi.ioEvents = st.ffi.ioEvents ++ newIo ∧
        ∀ l : List HolIoEvent,
          evaluateDecs { st with ffi := { st.ffi with ioEvents := l } } env ds =
            ({ st' with ffi := { st'.ffi with ioEvents := l ++ newIo } }, res)) := by
  have hcur :
      (∀ (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp),
        HistoryExpsAt s env es) ∧
      (∀ (s : State σ) (env : SemEnv Value) (v : Value)
        (rows : List (Pat × AstHOL.Exp)) (err : Value),
        HistoryMatchAt s env v rows err) ∧
      (∀ (s : State σ) (env : SemEnv Value) (ds : List Dec),
        HistoryDecsAt s env ds) := by
    apply fullEvaluateInd (HistoryExpsAt (σ := σ)) (HistoryMatchAt (σ := σ))
      (HistoryDecsAt (σ := σ))
    exact ⟨historyExpsNil, historyExpsCons, historyLit, historyRaise, historyHandle,
      historyCon, historyVar, historyFn, historyApp, historyLog, historyIf,
      historyMat, historyLet, historyLetrec, historyTannot, historyLannot,
      historyMatchNil, historyMatchCons, historyDecsNil, historyDecsCons,
      historyDlet, historyDletrec, historyDtype, historyDtabbrev,
      historyDenv, historyDexn, historyDmod, historyDlocal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro st env exp st' res hrun
    obtain ⟨newIo, hnew, hrep⟩ := hcur.1 st env exp st' res hrun
    exact ⟨newIo, hnew, fun l => hrep l⟩
  · intro st env v pes err st' res hrun
    obtain ⟨newIo, hnew, hrep⟩ := hcur.2.1 st env v pes err st' res hrun
    exact ⟨newIo, hnew, fun l => hrep l⟩
  · intro st env ds st' res hrun
    obtain ⟨newIo, hnew, hrep⟩ := hcur.2.2 st env ds st' res hrun
    exact ⟨newIo, hnew, fun l => hrep l⟩

/-- Adding the initial event history to the final history of an evaluation run.
The proof applies the expression and match conjuncts of
`evaluateHistoryIrrelevance` to the empty-log run and replays at the original
state's history. Length note: HOL is 20 lines (1225-1244), Lean is 42 lines
using evaluateHistoryIrrelevance (about 2.1x), disclosed over 2x. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_add_history"]
theorem evaluateAddHistory {σ : Type} :
    (∀ (st : State σ) (env : SemEnv Value) (exp : List AstHOL.Exp)
      (st' : State σ) (res : Result (List Value) Value),
      evaluate { st with ffi := { st.ffi with ioEvents := [] } } env exp = (st', res) →
      evaluate st env exp =
        ({ st' with ffi := { st'.ffi with ioEvents :=
            st.ffi.ioEvents ++ st'.ffi.ioEvents } }, res)) ∧
    (∀ (st : State σ) (env : SemEnv Value) (v : Value)
      (pes : List (Pat × AstHOL.Exp)) (err_v : Value)
      (st' : State σ) (res : Result (List Value) Value),
      evaluateMatch { st with ffi := { st.ffi with ioEvents := [] } } env v pes err_v =
        (st', res) →
      evaluateMatch st env v pes err_v =
        ({ st' with ffi := { st'.ffi with ioEvents :=
            st.ffi.ioEvents ++ st'.ffi.ioEvents } }, res)) := by
  refine ⟨?_, ?_⟩
  · intro st env exp st' res hrun
    let st0 := { st with ffi := { st.ffi with ioEvents := [] } }
    obtain ⟨newIo, hnew, hrep⟩ := (evaluateHistoryIrrelevance (σ := σ)).1
      st0 env exp st' res hrun
    have hnew' : st'.ffi.ioEvents = newIo := by
      simpa [st0] using hnew
    have hrepL := hrep st.ffi.ioEvents
    have hst0 : { st0 with ffi := { st0.ffi with ioEvents := st.ffi.ioEvents } } = st := by
      cases st
      simp [st0]
    rw [hst0] at hrepL
    rw [← hnew'] at hrepL
    exact hrepL
  · intro st env v pes err st' res hrun
    let st0 := { st with ffi := { st.ffi with ioEvents := [] } }
    obtain ⟨newIo, hnew, hrep⟩ := (evaluateHistoryIrrelevance (σ := σ)).2.1
      st0 env v pes err st' res hrun
    have hnew' : st'.ffi.ioEvents = newIo := by
      simpa [st0] using hnew
    have hrepL := hrep st.ffi.ioEvents
    have hst0 : { st0 with ffi := { st0.ffi with ioEvents := st.ffi.ioEvents } } = st := by
      cases st
      simp [st0]
    rw [hst0] at hrepL
    rw [← hnew'] at hrepL
    exact hrepL

end Flapjack.EvaluateProps
