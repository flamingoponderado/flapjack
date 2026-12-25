module

public import Flapjack.EvaluateProps.DoApp
public import Flapjack.EvaluateProps.EvaluateFfiFull
public import Flapjack.EvaluateHOL.Induction
public import Flapjack.EvaluateHOL.ClockFull
public import Flapjack.EvaluateProps.StampSet
public import Flapjack.EvaluateProps.NoEval

@[expose] public section

/-! Replacing the FFI state preserves an evaluation whose FFI is unchanged and
whose result is not an FFI error. Evaluation inherits the rational-cut
assumption (SOUNDNESS item 8). -/
namespace Flapjack.EvaluateProps
open Flapjack.SemanticPrimitivesHOL Flapjack.NamespaceHOL Flapjack.AstHOL Flapjack.EvaluateHOL

/-- Flapjack helper rendering HOL's record update `s with ffi := nffi`, which
changes the FFI type parameter and so is not a Lean record update. -/
def stateWithFfi {σ τ : Type} (s : State σ) (nffi : HolFfiState τ) : State τ :=
  { clock := s.clock, refs := s.refs, ffi := nffi, nextTypeStamp := s.nextTypeStamp,
    nextExnStamp := s.nextExnStamp, evalState := s.evalState }


/-- Flapjack helper: the source evaluator's type-error result, specialised to
the declaration environment result type. -/
private theorem typeErrorDecs {σ : Type} (st : State σ) :
    typeError (α := SemEnv Value) st = (st, .err (.abort .typeError)) := rfl

/-- Flapjack helper: the source evaluator's type-error result, specialised to
the expression-list result type. -/
private theorem typeErrorExps {σ : Type} (st : State σ) :
    typeError (α := List Value) st = (st, .err (.abort .typeError)) := rfl

/-- Flapjack helper: expression evaluation only extends the FFI trace. -/
private theorem evalIoMono {σ : Type} (st : State σ) (env : SemEnv Value)
    (es : List AstHOL.Exp) (st' : State σ) (result : Result (List Value) Value)
    (h : evaluate st env es = (st', result)) : ioEventsMonoHOL st.ffi st'.ffi :=
  (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).1 st env es st' result h
private theorem matchIoMono {σ : Type} (st : State σ) (env : SemEnv Value) (value : Value)
    (clauses : List (Pat × AstHOL.Exp)) (err : Value) (st' : State σ)
    (result : Result (List Value) Value)
    (h : evaluateMatch st env value clauses err = (st', result)) :
    ioEventsMonoHOL st.ffi st'.ffi :=
  (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.1 st env value clauses err st' result h

/-- Flapjack helper: declaration evaluation only extends the FFI trace. -/
private theorem decsIoMono {σ : Type} (st : State σ) (env : SemEnv Value) (ds : List Dec)
    (st' : State σ) (result : Result (SemEnv Value) Value)
    (h : evaluateDecs st env ds = (st', result)) : ioEventsMonoHOL st.ffi st'.ffi :=
  (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2 st env ds st' result h

/-- Flapjack induction infrastructure: the expression conjunct of
`evaluate_ffi_intro`. -/
def FfiExpsAt {σ : Type} (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp) : Prop :=
  ∀ (s' : State σ) (r : Result (List Value) Value),
    evaluate s env es = (s', r) → s'.ffi = s.ffi →
    (∀ outcome : HolFinalEvent, r ≠ .err (.abort (.ffiError outcome))) →
    ∀ (τ : Type) (nffi : HolFfiState τ),
      evaluate (stateWithFfi s nffi) env es = (stateWithFfi s' nffi, r)

/-- Flapjack induction infrastructure: the pattern-match conjunct. -/
def FfiMatchAt {σ : Type} (s : State σ) (env : SemEnv Value) (value : Value)
    (clauses : List (Pat × AstHOL.Exp)) (err : Value) : Prop :=
  ∀ (s' : State σ) (r : Result (List Value) Value),
    evaluateMatch s env value clauses err = (s', r) → s'.ffi = s.ffi →
    (∀ outcome : HolFinalEvent, r ≠ .err (.abort (.ffiError outcome))) →
    ∀ (τ : Type) (nffi : HolFfiState τ),
      evaluateMatch (stateWithFfi s nffi) env value clauses err = (stateWithFfi s' nffi, r)

/-- Flapjack induction infrastructure: the declaration conjunct. -/
def FfiDecsAt {σ : Type} (s : State σ) (env : SemEnv Value) (ds : List Dec) : Prop :=
  ∀ (s' : State σ) (r : Result (SemEnv Value) Value),
    evaluateDecs s env ds = (s', r) → s'.ffi = s.ffi →
    (∀ outcome : HolFinalEvent, r ≠ .err (.abort (.ffiError outcome))) →
    ∀ (τ : Type) (nffi : HolFfiState τ),
      evaluateDecs (stateWithFfi s nffi) env ds = (stateWithFfi s' nffi, r)

/-- The empty-expression induction case. -/
theorem ffiIntroExpsNil {σ : Type} (s : State σ) (env : SemEnv Value) :
    FfiExpsAt s env [] := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluate] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluate]

/-- The literal induction case. -/
theorem ffiIntroLit {σ : Type} (s : State σ) (env : SemEnv Value) (lit : Lit) :
    FfiExpsAt s env [.lit lit] := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluate] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluate]

/-- The function induction case. -/
theorem ffiIntroFn {σ : Type} (s : State σ) (env : SemEnv Value) (name : VarN)
    (body : AstHOL.Exp) :
    FfiExpsAt s env [.fn name body] := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluate] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluate]

/-- The variable induction case. -/
theorem ffiIntroVar {σ : Type} (s : State σ) (env : SemEnv Value) (name : Ident ModN VarN) :
    FfiExpsAt s env [.var name] := by
  intro s' r hrun hffi herr τ nffi
  simp only [evaluate] at hrun ⊢
  split at hrun
  · simp only [typeError, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp only [typeError]
  · simp only [Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp [stateWithFfi]

/-- The empty pattern-match induction case. -/
theorem ffiIntroMatchNil {σ : Type} (s : State σ) (env : SemEnv Value) (value : Value)
    (err : Value) :
    FfiMatchAt s env value [] err := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluateMatch] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluateMatch]

/-- The empty-declaration induction case. -/
theorem ffiIntroDecsNil {σ : Type} (s : State σ) (env : SemEnv Value) :
    FfiDecsAt s env [] := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluateDecs] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluateDecs]

/-- The raise induction case. -/
theorem ffiIntroRaise {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (ih : FfiExpsAt s env [expr]) : FfiExpsAt s env [.raise expr] := by
  intro s' r hrun hffi herr τ nffi
  simp only [evaluate] at hrun ⊢
  cases h1 : evaluate s env [expr] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [ih m (.err error) h1 hffi herr τ nffi]
    | val values =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [ih m (.val values) h1 hffi (fun outcome heq => by cases heq) τ nffi]

/-- The type-annotation induction case. -/
theorem ffiIntroTannot {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (typ : AstT) (ih : FfiExpsAt s env [expr]) : FfiExpsAt s env [.tannot expr typ] := by
  intro s' r hrun hffi herr τ nffi
  simp only [evaluate] at hrun ⊢
  exact ih s' r hrun hffi herr τ nffi

/-- The location-annotation induction case. -/
theorem ffiIntroLannot {σ : Type} (s : State σ) (env : SemEnv Value) (expr : AstHOL.Exp)
    (loc : Flapjack.Misc.Location.Locs) (ih : FfiExpsAt s env [expr]) :
    FfiExpsAt s env [.lannot expr loc] := by
  intro s' r hrun hffi herr τ nffi
  simp only [evaluate] at hrun ⊢
  exact ih s' r hrun hffi herr τ nffi

/-- The expression-list sequencing induction case. -/
theorem ffiIntroExpsCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (first second : AstHOL.Exp) (rest : List AstHOL.Exp)
    (ih : (∀ middle outcome values, evaluate s env [first] = (middle, outcome) ∧
      outcome = .val values → FfiExpsAt middle env (second :: rest)) ∧ FfiExpsAt s env [first]) :
    FfiExpsAt s env (first :: second :: rest) := by
  obtain ⟨tailIH, firstIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluateConsSource] at hrun
  simp only [evaluateConsSource]
  cases h1 : evaluate s env [first] with
  | mk m r1 =>
    cases r1 with
    | err error =>
      simp only [h1, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [firstIH m (.err error) h1 hffi herr τ nffi]
    | val values =>
      simp only [h1] at hrun
      cases h2 : evaluate m env (second :: rest) with
      | mk s2 r2 =>
        cases r2 with
        | err error =>
          simp only [h2, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have hmono1 := evalIoMono s env [first] m (.val values) h1
          have hmono2 := evalIoMono m env (second :: rest) s2 (.err error) h2
          have hmono2' : ioEventsMonoHOL m.ffi s.ffi := by
            rw [← hffi]
            exact hmono2
          have hmffi : m.ffi = s.ffi := ioEventsMonoHOL_antisym m.ffi s.ffi ⟨hmono2', hmono1⟩
          rw [firstIH m (.val values) h1 hmffi (fun outcome heq => by cases heq) τ nffi]
          simp only []
          rw [tailIH m (.val values) values ⟨h1, rfl⟩ s2 (.err error) h2
            (hffi.trans hmffi.symm) herr τ nffi]
        | val tail =>
          simp only [h2, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have hmono1 := evalIoMono s env [first] m (.val values) h1
          have hmono2 := evalIoMono m env (second :: rest) s2 (.val tail) h2
          have hmono2' : ioEventsMonoHOL m.ffi s.ffi := by
            rw [← hffi]
            exact hmono2
          have hmffi : m.ffi = s.ffi := ioEventsMonoHOL_antisym m.ffi s.ffi ⟨hmono2', hmono1⟩
          rw [firstIH m (.val values) h1 hmffi (fun outcome heq => by cases heq) τ nffi]
          simp only []
          rw [tailIH m (.val values) values ⟨h1, rfl⟩ s2 (.val tail) h2
            (hffi.trans hmffi.symm) (fun outcome heq => by cases heq) τ nffi]

/-- The type-abbreviation induction case. -/
theorem ffiIntroDtabbrev {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (vars : List TvarN) (name : TypeN) (typ : AstT) :
    FfiDecsAt s env [.dtabbrev loc vars name typ] := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluateDecs] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluateDecs]

/-- The exception-declaration induction case. -/
theorem ffiIntroDexn {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (name : ConN) (types : List AstT) :
    FfiDecsAt s env [.dexn loc name types] := by
  intro s' r hrun _ _ τ nffi
  simp only [evaluateDecs] at hrun
  obtain ⟨rfl, rfl⟩ := hrun
  simp only [evaluateDecs]
  simp [stateWithFfi]

/-- The datatype-declaration induction case. -/
theorem ffiIntroDtype {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (types : TypeDef) : FfiDecsAt s env [.dtype loc types] := by
  intro s' r hrun _ _ τ nffi
  cases check : types.all checkDupCtors
  all_goals simp [evaluateDecs, check, typeError] at hrun
  all_goals obtain ⟨rfl, rfl⟩ := hrun
  all_goals simp [evaluateDecs, check, typeError, stateWithFfi]

/-- The recursive-declaration induction case. -/
theorem ffiIntroDletrec {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (funs : List (VarN × VarN × AstHOL.Exp)) :
    FfiDecsAt s env [.dletrec loc funs] := by
  intro s' r hrun _ _ τ nffi
  cases check : (decide (funs.map fun (name, _, _) => name).Nodup &&
      funs.all (fun (_, _, expr) => everyExp (oneConCheck env.c) expr))
  all_goals simp [evaluateDecs, check, typeError] at hrun
  all_goals obtain ⟨rfl, rfl⟩ := hrun
  all_goals simp [evaluateDecs, check, typeError, stateWithFfi]

/-- The environment-declaration induction case. -/
theorem ffiIntroDenv {σ : Type} (s : State σ) (env : SemEnv Value) (name : VarN) :
    FfiDecsAt s env [.denv name] := by
  intro s' r hrun _ _ τ nffi
  cases envRun : declareEnv s.evalState env with
  | none =>
    simp [evaluateDecs, envRun, typeError] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp [evaluateDecs, envRun, typeError, stateWithFfi]
  | some pair =>
    obtain ⟨value, evalState⟩ := pair
    simp [evaluateDecs, envRun] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    simp [evaluateDecs, envRun, stateWithFfi]

/-- Flapjack helper: clock decrement commutes with the FFI replacement. -/
private theorem decClockStateWithFfi {σ τ : Type} (st : State σ) (nffi : HolFfiState τ) :
    decClock (stateWithFfi st nffi) = stateWithFfi (decClock st) nffi := rfl

/-- Flapjack helper: an intermediate state whose FFI trace both starts and ends
the enclosing evaluation keeps the initial FFI state. -/
private theorem ffiMidEqOfMono {σ : Type} {a b c : HolFfiState σ}
    (hab : ioEventsMonoHOL a b) (hbc : ioEventsMonoHOL b c) (hca : c = a) : b = a :=
  ioEventsMonoHOL_antisym b a ⟨hca ▸ hbc, hab⟩

/-- Flapjack helper: the same FFI-error equation at another result type. -/
private theorem resultErrEqFfiError {α β : Type} {e : ErrorResult Value} {o : HolFinalEvent}
    (h : (@Result.err α Value e) = .err (.abort (.ffiError o))) :
    (@Result.err β Value e) = .err (.abort (.ffiError o)) := by
  cases h
  rfl

/-- The conditional induction case. -/
theorem ffiIntroIf {σ : Type} (s : State σ) (env : SemEnv Value)
    (cond yes no : AstHOL.Exp)
    (ih : (∀ middle outcome values branch, evaluate s env [cond] = (middle, outcome) ∧
      outcome = .val values ∧ doIf (headValue values) yes no = some branch →
      FfiExpsAt middle env [branch]) ∧ FfiExpsAt s env [cond]) :
    FfiExpsAt s env [.if_ cond yes no] := by
  obtain ⟨branchIH, condIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluate, (fixClockEvaluate s env [cond] []).1] at hrun
  cases condRun : evaluate s env [cond] with
  | mk middle result =>
    cases result with
    | err error =>
      simp only [condRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluate, (fixClockEvaluate _ _ [cond] []).1,
        condIH middle (.err error) condRun hffi herr τ nffi]
    | val values =>
      simp only [condRun] at hrun
      cases hif : doIf (headValue values) yes no with
      | none =>
        rw [hif] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [evaluate, (fixClockEvaluate _ _ [cond] []).1,
          condIH middle (.val values) condRun hffi (fun outcome heq => by cases heq) τ nffi]
        simp only []
        rw [hif, typeErrorExps]
      | some branch =>
        rw [hif] at hrun
        have hmonoCond := evalIoMono s env [cond] middle (.val values) condRun
        have hmonoBranch := evalIoMono middle env [branch] s' r hrun
        have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoCond hmonoBranch hffi
        have targetCond := condIH middle (.val values) condRun hmid
          (fun outcome heq => by cases heq) τ nffi
        have targetBranch := branchIH middle (.val values) values branch ⟨condRun, rfl, hif⟩ s' r
          hrun (hffi.trans hmid.symm) herr τ nffi
        rw [evaluate, (fixClockEvaluate _ _ [cond] []).1, targetCond]
        simp only []
        rw [hif]
        simp only []
        rw [targetBranch]

/-- The match-expression induction case. -/
theorem ffiIntroMat {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp))
    (ih : (∀ middle outcome values, evaluate s env [expr] = (middle, outcome) ∧
      outcome = .val values ∧
      canPmatchAll env.c middle.refs (rows.map Prod.fst) (headValue values) = true →
      FfiMatchAt middle env (headValue values) rows bindExnV) ∧ FfiExpsAt s env [expr]) :
    FfiExpsAt s env [.mat expr rows] := by
  obtain ⟨matchIH, exprIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluate, (fixClockEvaluate s env [expr] []).1] at hrun
  cases exprRun : evaluate s env [expr] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [exprRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluate, (fixClockEvaluate _ _ [expr] []).1,
        exprIH middle (.err error) exprRun hffi herr τ nffi]
    | val values =>
      rw [exprRun] at hrun
      simp only [] at hrun
      cases hcheck : canPmatchAll env.c middle.refs (rows.map Prod.fst) (headValue values) with
      | false =>
        simp only [hcheck, Bool.false_eq_true, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [evaluate, (fixClockEvaluate _ _ [expr] []).1,
          exprIH middle (.val values) exprRun hffi (fun outcome heq => by cases heq) τ nffi]
        simp only []
        simp only [stateWithFfi]
        simp only [hcheck, Bool.false_eq_true, ↓reduceIte]
        rw [typeErrorExps]
      | true =>
        simp only [hcheck, ↓reduceIte] at hrun
        have hmonoExpr := evalIoMono s env [expr] middle (.val values) exprRun
        have hmonoMatch := matchIoMono middle env (headValue values) rows bindExnV s' r hrun
        have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoExpr hmonoMatch hffi
        have targetExpr := exprIH middle (.val values) exprRun hmid
          (fun outcome heq => by cases heq) τ nffi
        have targetMatch := matchIH middle (.val values) values ⟨exprRun, rfl, hcheck⟩ s' r
          hrun (hffi.trans hmid.symm) herr τ nffi
        have hcheckFfi : canPmatchAll env.c (stateWithFfi middle nffi).refs
            (rows.map Prod.fst) (headValue values) = true := hcheck
        rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, targetExpr]
        simp only []
        rw [hcheckFfi, targetMatch]
        simp only [↓reduceIte]

/-- The exception-handler induction case. -/
theorem ffiIntroHandle {σ : Type} (s : State σ) (env : SemEnv Value)
    (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp))
    (ih : (∀ middle outcome err value, evaluate s env [expr] = (middle, outcome) ∧
      outcome = .err err ∧ err = .raise value ∧
      canPmatchAll env.c middle.refs (rows.map Prod.fst) value = true →
      FfiMatchAt middle env value rows value) ∧ FfiExpsAt s env [expr]) :
    FfiExpsAt s env [.handle expr rows] := by
  obtain ⟨matchIH, exprIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluate, (fixClockEvaluate s env [expr] []).1] at hrun
  cases exprRun : evaluate s env [expr] with
  | mk middle result =>
    cases result with
    | val values =>
      rw [exprRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluate, (fixClockEvaluate _ _ [expr] []).1,
        exprIH middle (.val values) exprRun hffi (fun outcome heq => by cases heq) τ nffi]
    | err error =>
      cases error with
      | abort err =>
        rw [exprRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [evaluate, (fixClockEvaluate _ _ [expr] []).1,
          exprIH middle (.err (.abort err)) exprRun hffi herr τ nffi]
      | raise value =>
        rw [exprRun] at hrun
        simp only [] at hrun
        cases hcheck : canPmatchAll env.c middle.refs (rows.map Prod.fst) value with
        | false =>
          simp only [hcheck, Bool.false_eq_true, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          rw [evaluate, (fixClockEvaluate _ _ [expr] []).1,
            exprIH middle (.err (.raise value)) exprRun hffi
              (fun outcome heq => by cases heq) τ nffi]
          simp only []
          simp only [stateWithFfi]
          simp only [hcheck, Bool.false_eq_true, ↓reduceIte]
          rw [typeErrorExps]
        | true =>
          simp only [hcheck, ↓reduceIte] at hrun
          have hmonoExpr := evalIoMono s env [expr] middle (.err (.raise value)) exprRun
          have hmonoMatch := matchIoMono middle env value rows value s' r hrun
          have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoExpr hmonoMatch hffi
          have targetExpr := exprIH middle (.err (.raise value)) exprRun hmid
            (fun outcome heq => by cases heq) τ nffi
          have targetMatch := matchIH middle (.err (.raise value)) (.raise value) value
            ⟨exprRun, rfl, rfl, hcheck⟩ s' r hrun (hffi.trans hmid.symm) herr τ nffi
          have hcheckFfi : canPmatchAll env.c (stateWithFfi middle nffi).refs
              (rows.map Prod.fst) value = true := hcheck
          rw [evaluate, (fixClockEvaluate _ _ [expr] []).1, targetExpr]
          simp only []
          rw [hcheckFfi, targetMatch]
          simp only [↓reduceIte]

/-- The short-circuit induction case. -/
theorem ffiIntroLog {σ : Type} (s : State σ) (env : SemEnv Value)
    (op : Lop) (first second : AstHOL.Exp)
    (ih : (∀ middle outcome values selection branch, evaluate s env [first] = (middle, outcome) ∧
      outcome = .val values ∧ doLog op (headValue values) second = some selection ∧
      selection = .exp branch →
      FfiExpsAt middle env [branch]) ∧ FfiExpsAt s env [first]) :
    FfiExpsAt s env [.log op first second] := by
  obtain ⟨branchIH, firstIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluate, (fixClockEvaluate s env [first] []).1] at hrun
  cases firstRun : evaluate s env [first] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [firstRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluate, (fixClockEvaluate _ _ [first] []).1,
        firstIH middle (.err error) firstRun hffi herr τ nffi]
    | val values =>
      rw [firstRun] at hrun
      simp only [] at hrun
      cases hlog : doLog op (headValue values) second with
      | none =>
        rw [hlog] at hrun
        simp only [typeError, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [evaluate, (fixClockEvaluate _ _ [first] []).1,
          firstIH middle (.val values) firstRun hffi (fun outcome heq => by cases heq) τ nffi]
        simp only []
        rw [hlog, typeErrorExps]
      | some selection =>
        cases selection with
        | val v =>
          rw [hlog, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          rw [evaluate, (fixClockEvaluate _ _ [first] []).1,
            firstIH middle (.val values) firstRun hffi (fun outcome heq => by cases heq) τ nffi]
          simp only []
          rw [hlog]
        | exp branch =>
          rw [hlog] at hrun
          have hmonoFirst := evalIoMono s env [first] middle (.val values) firstRun
          have hmonoBranch := evalIoMono middle env [branch] s' r hrun
          have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoFirst hmonoBranch hffi
          have targetFirst := firstIH middle (.val values) firstRun hmid
            (fun outcome heq => by cases heq) τ nffi
          have targetBranch := branchIH middle (.val values) values (.exp branch) branch
            ⟨firstRun, rfl, hlog, rfl⟩ s' r hrun (hffi.trans hmid.symm) herr τ nffi
          rw [evaluate, (fixClockEvaluate _ _ [first] []).1, targetFirst]
          simp only []
          rw [hlog]
          simp only []
          rw [targetBranch]

/-- The recursive-binding induction case. -/
theorem ffiIntroLetrec {σ : Type} (s : State σ) (env : SemEnv Value)
    (funs : List (VarN × VarN × AstHOL.Exp)) (body : AstHOL.Exp)
    (ih : (funs.map fun (name, _, _) => name).Nodup →
      FfiExpsAt s { env with v := buildRecEnv funs env env.v } [body]) :
    FfiExpsAt s env [.letrec funs body] := by
  intro s' r hrun hffi herr τ nffi
  by_cases distinct : (funs.map fun (name, _, _) => name).Nodup
  · simp only [evaluate, distinct, ↓reduceIte] at hrun
    rw [evaluate]
    simp only [distinct, ↓reduceIte]
    exact ih distinct s' r hrun hffi herr τ nffi
  · simp only [evaluate, distinct, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [evaluate]
    simp only [distinct, ↓reduceIte]
    rw [typeErrorExps]

/-- The constructor-expression induction case. -/
theorem ffiIntroCon {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : Option (Ident ModN ConN)) (args : List AstHOL.Exp)
    (ih : doConCheck env.c name args.length = true → FfiExpsAt s env args.reverse) :
    FfiExpsAt s env [.con name args] := by
  intro s' r hrun hffi herr τ nffi
  by_cases check : doConCheck env.c name args.length = true
  · simp only [evaluate, check, ↓reduceIte] at hrun
    cases argsRun : evaluate s env args.reverse with
    | mk middle result =>
      cases result with
      | err error =>
        rw [argsRun, Prod.mk.injEq] at hrun
        obtain ⟨rfl, rfl⟩ := hrun
        rw [evaluate]
        simp only [check, ↓reduceIte]
        rw [ih check middle (.err error) argsRun hffi herr τ nffi]
      | val values =>
        rw [argsRun] at hrun
        simp only [] at hrun
        cases built : buildConv env.c name values.reverse with
        | none =>
          simp only [built, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have target := ih check middle (.val values) argsRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluate]
          simp only [check, ↓reduceIte]
          rw [target]
          simp only []
          rw [built, typeErrorExps]
        | some value =>
          rw [built, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have target := ih check middle (.val values) argsRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluate]
          simp only [check, ↓reduceIte]
          rw [target]
          simp only []
          rw [built]
  · simp only [evaluate, check, typeError] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [evaluate]
    simp only [check, Bool.false_eq_true, ↓reduceIte]
    rw [typeErrorExps]

/-- The let-expression induction case. -/
theorem ffiIntroLet {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : Option VarN) (bound body : AstHOL.Exp)
    (ih : (∀ middle outcome values, evaluate s env [bound] = (middle, outcome) ∧
      outcome = .val values →
      FfiExpsAt middle { env with v := nsOptBind name (headValue values) env.v } [body]) ∧
      FfiExpsAt s env [bound]) : FfiExpsAt s env [.let_ name bound body] := by
  obtain ⟨bodyIH, boundIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluate, (fixClockEvaluate s env [bound] []).1] at hrun
  cases boundRun : evaluate s env [bound] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [boundRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluate, (fixClockEvaluate _ _ [bound] []).1,
        boundIH middle (.err error) boundRun hffi herr τ nffi]
    | val values =>
      rw [boundRun] at hrun
      simp only [] at hrun
      have hmonoBound := evalIoMono s env [bound] middle (.val values) boundRun
      have hmonoBody := evalIoMono middle
        { env with v := nsOptBind name (headValue values) env.v } [body] s' r hrun
      have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoBound hmonoBody hffi
      have targetBound := boundIH middle (.val values) boundRun hmid
        (fun outcome heq => by cases heq) τ nffi
      have targetBody := bodyIH middle (.val values) values ⟨boundRun, rfl⟩ s' r hrun
        (hffi.trans hmid.symm) herr τ nffi
      rw [evaluate, (fixClockEvaluate _ _ [bound] []).1, targetBound]
      simp only []
      rw [targetBody]

/-- The module-declaration induction case. -/
theorem ffiIntroDmod {σ : Type} (s : State σ) (env : SemEnv Value)
    (name : ModN) (decs : List Dec) (ih : FfiDecsAt s env decs) :
    FfiDecsAt s env [.dmod name decs] := by
  intro s' r hrun hffi herr τ nffi
  rw [evaluateDecs] at hrun
  cases innerRun : evaluateDecs s env decs with
  | mk middle result =>
    cases result with
    | err error =>
      simp only [innerRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluateDecs, ih middle (.err error) innerRun hffi herr τ nffi]
    | val inner =>
      simp only [innerRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluateDecs, ih middle (.val inner) innerRun hffi
        (fun outcome heq => by cases heq) τ nffi]

/-- The value-declaration induction case. -/
theorem ffiIntroDlet {σ : Type} (s : State σ) (env : SemEnv Value)
    (loc : Flapjack.Misc.Location.Locs) (pat : Pat) (expr : AstHOL.Exp)
    (ih : (patBindings pat).Nodup ∧ everyExp (oneConCheck env.c) expr = true →
      FfiExpsAt s env [expr]) : FfiDecsAt s env [.dlet loc pat expr] := by
  intro s' r hrun hffi herr τ nffi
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
        rw [evaluateDecs]
        simp only [guard, ↓reduceIte]
        rw [ih parts middle (.err error) subRun hffi
          (fun outcome heq => herr outcome (resultErrEqFfiError heq)) τ nffi]
      | val values =>
        rw [subRun] at hrun
        simp only [] at hrun
        cases matched : pmatch env.c middle.refs pat (headValue values) [] with
        | noMatch =>
          rw [matched, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have matchedFfi : pmatch env.c (stateWithFfi middle nffi).refs pat
              (headValue values) [] = .noMatch := matched
          have target := ih parts middle (.val values) subRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluateDecs]
          simp only [guard, ↓reduceIte]
          rw [target]
          simp only []
          rw [matchedFfi]
        | typeError =>
          simp only [matched, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have matchedFfi : pmatch env.c (stateWithFfi middle nffi).refs pat
              (headValue values) [] = .typeError := matched
          have target := ih parts middle (.val values) subRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluateDecs]
          simp only [guard, ↓reduceIte]
          rw [target]
          simp only []
          rw [matchedFfi, typeErrorDecs]
        | «match» bindings =>
          rw [matched, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have matchedFfi : pmatch env.c (stateWithFfi middle nffi).refs pat
              (headValue values) [] = .match bindings := matched
          have target := ih parts middle (.val values) subRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluateDecs]
          simp only [guard, ↓reduceIte]
          rw [target]
          simp only []
          rw [matchedFfi]
  · simp only [evaluateDecs, guard, typeError] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [evaluateDecs]
    simp only [guard, Bool.false_eq_true, ↓reduceIte]
    rw [typeErrorDecs]

/-- The nonempty-match induction case. -/
theorem ffiIntroMatchCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (x : Value) (pat : Pat) (expr : AstHOL.Exp) (rows : List (Pat × AstHOL.Exp)) (err : Value)
    (ih : (∀ bindings, (patBindings pat).Nodup ∧ pmatch env.c s.refs pat x [] = .match bindings →
      FfiExpsAt s { env with v := nsAppend (alistToNs bindings) env.v } [expr]) ∧
      ((patBindings pat).Nodup ∧ pmatch env.c s.refs pat x [] = .noMatch →
        FfiMatchAt s env x rows err)) : FfiMatchAt s env x ((pat, expr) :: rows) err := by
  obtain ⟨bodyIH, restIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  by_cases distinct : (patBindings pat).Nodup
  · simp only [evaluateMatch, distinct, ↓reduceIte] at hrun
    cases matched : pmatch env.c s.refs pat x [] with
    | noMatch =>
      rw [matched] at hrun
      have matchedFfi : pmatch env.c (stateWithFfi s nffi).refs pat x [] = .noMatch := matched
      rw [evaluateMatch]
      simp only [distinct, ↓reduceIte, matchedFfi]
      exact restIH ⟨distinct, matched⟩ s' r hrun hffi herr τ nffi
    | typeError =>
      simp only [matched, typeError, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      have matchedFfi : pmatch env.c (stateWithFfi s nffi).refs pat x [] = .typeError := matched
      rw [evaluateMatch]
      simp only [distinct, ↓reduceIte, matchedFfi]
      rw [typeErrorExps]
    | «match» bindings =>
      rw [matched] at hrun
      have matchedFfi : pmatch env.c (stateWithFfi s nffi).refs pat x [] = .match bindings :=
        matched
      rw [evaluateMatch]
      simp only [distinct, ↓reduceIte, matchedFfi]
      exact bodyIH bindings ⟨distinct, matched⟩ s' r hrun hffi herr τ nffi
  · simp only [evaluateMatch, distinct, ↓reduceIte, typeError, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    rw [evaluateMatch]
    simp only [distinct, ↓reduceIte]
    rw [typeErrorExps]

/-- The declaration-list sequencing induction case. -/
theorem ffiIntroDecsCons {σ : Type} (s : State σ) (env : SemEnv Value)
    (first second : Dec) (rest : List Dec)
    (ih : (∀ middle outcome inner, evaluateDecs s env [first] = (middle, outcome) ∧
      outcome = .val inner → FfiDecsAt middle (extendDecEnv inner env) (second :: rest)) ∧
      FfiDecsAt s env [first]) : FfiDecsAt s env (first :: second :: rest) := by
  obtain ⟨tailIH, firstIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluateDecsConsSource] at hrun
  cases firstRun : evaluateDecs s env [first] with
  | mk middle result =>
    cases result with
    | err error =>
      rw [firstRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluateDecsConsSource, firstIH middle (.err error) firstRun hffi herr τ nffi]
    | val inner =>
      rw [firstRun] at hrun
      simp only [] at hrun
      cases tailRun : evaluateDecs middle (extendDecEnv inner env) (second :: rest) with
      | mk last tailResult =>
        cases tailResult with
        | err error =>
          rw [tailRun] at hrun
          simp only [] at hrun
          have hlast : last = s' := congrArg Prod.fst hrun
          have hres : combineDecResult inner (.err error) = r := congrArg Prod.snd hrun
          have hmonoFirst := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
            s env [first] middle (.val inner) firstRun
          have hmonoTail := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
            middle (extendDecEnv inner env) (second :: rest) last (.err error) tailRun
          have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoFirst hmonoTail (hlast ▸ hffi)
          have targetFirst := firstIH middle (.val inner) firstRun hmid
            (fun outcome heq => by cases heq) τ nffi
          have targetTail := tailIH middle (.val inner) inner ⟨firstRun, rfl⟩ last (.err error)
            tailRun ((hlast ▸ hffi).trans hmid.symm)
            (fun outcome heq => herr outcome (hres ▸ heq)) τ nffi
          rw [evaluateDecsConsSource, targetFirst]
          simp only []
          rw [targetTail]
          rw [hlast, hres]
        | val inner2 =>
          rw [tailRun] at hrun
          simp only [] at hrun
          have hlast : last = s' := congrArg Prod.fst hrun
          have hres : combineDecResult inner (.val inner2) = r := congrArg Prod.snd hrun
          have hmonoFirst := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
            s env [first] middle (.val inner) firstRun
          have hmonoTail := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
            middle (extendDecEnv inner env) (second :: rest) last (.val inner2) tailRun
          have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoFirst hmonoTail (hlast ▸ hffi)
          have targetFirst := firstIH middle (.val inner) firstRun hmid
            (fun outcome heq => by cases heq) τ nffi
          have targetTail := tailIH middle (.val inner) inner ⟨firstRun, rfl⟩ last (.val inner2)
            tailRun ((hlast ▸ hffi).trans hmid.symm)
            (fun outcome heq => herr outcome (by
              rw [← hres]
              rw [heq]
              rfl)) τ nffi
          rw [evaluateDecsConsSource, targetFirst]
          simp only []
          rw [targetTail]
          rw [hlast, hres]

/-- The local-declaration induction case. -/
theorem ffiIntroDlocal {σ : Type} (s : State σ) (env : SemEnv Value)
    (locals decs : List Dec)
    (ih : (∀ middle outcome inner, evaluateDecs s env locals = (middle, outcome) ∧
      outcome = .val inner → FfiDecsAt middle (extendDecEnv inner env) decs) ∧
      FfiDecsAt s env locals) : FfiDecsAt s env [.dlocal locals decs] := by
  obtain ⟨bodyIH, localsIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluateDecs, (fixClockEvaluate s env [] locals).2] at hrun
  cases localRun : evaluateDecs s env locals with
  | mk middle result =>
    cases result with
    | err error =>
      simp only [localRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluateDecs, (fixClockEvaluate _ _ [] locals).2,
        localsIH middle (.err error) localRun hffi herr τ nffi]
    | val inner =>
      rw [localRun] at hrun
      simp only [] at hrun
      have hmonoLocal := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
        s env locals middle (.val inner) localRun
      have hmonoBody := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
        middle (extendDecEnv inner env) decs s' r hrun
      have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoLocal hmonoBody hffi
      have targetLocal := localsIH middle (.val inner) localRun hmid
        (fun outcome heq => by cases heq) τ nffi
      have targetBody := bodyIH middle (.val inner) inner ⟨localRun, rfl⟩ s' r hrun
        (hffi.trans hmid.symm) herr τ nffi
      rw [evaluateDecs, (fixClockEvaluate _ _ [] locals).2, targetLocal]
      simp only []
      rw [targetBody]

/-- Flapjack helper: the source evaluator's Eval dispatch is independent of the
FFI state. -/
private theorem doEvalResStateWithFfi {σ τ β : Type} (values : List Value) (st : State σ)
    (nffi : HolFfiState τ) (decoded : State σ) (res : Result (SemEnv Value × List Dec) β)
    (h : doEvalRes (β := β) values st = (decoded, res)) :
    doEvalRes values (stateWithFfi st nffi) = (stateWithFfi decoded nffi, res) := by
  cases hdoEval : doEval values st.evalState with
  | none =>
    simp only [doEvalRes, hdoEval, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [doEvalRes, stateWithFfi, hdoEval]
  | some result =>
    obtain ⟨env, decs, evalState⟩ := result
    simp only [doEvalRes, hdoEval, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp only [doEvalRes, stateWithFfi, hdoEval]


/-- Flapjack helper: a non-FFI-error fact transports across the result type
parameter. -/
private theorem resultErrNeFfiError {α β : Type} (e : ErrorResult Value)
    (h : ∀ outcome, (@Result.err α Value e) ≠ .err (.abort (.ffiError outcome))) :
    ∀ outcome, (@Result.err β Value e) ≠ .err (.abort (.ffiError outcome)) := by
  intro outcome heq
  apply h outcome
  injection heq with h1
  rw [h1]

/-- Flapjack helper: a clock clamp is redundant when the FFI replacement is
applied to both states. -/
private theorem fixClockStateWithFfi {σ τ α : Type} (st : State σ) (nffi : HolFfiState τ)
    (next : State σ) (res : α) (h : next.clock ≤ st.clock) :
    fixClock (stateWithFfi st nffi) (stateWithFfi next nffi, res)
      = (stateWithFfi next nffi, res) := by
  simp only [fixClock, stateWithFfi, Nat.min_eq_left h]

/-- Flapjack helper: declaration evaluation never increases the clock. -/
private theorem evaluateDecsClock {σ : Type} (st next : State σ) (env : SemEnv Value)
    (decs : List Dec) (res : Result (SemEnv Value) Value)
    (h : evaluateDecs st env decs = (next, res)) : next.clock ≤ st.clock :=
  evaluateDecsClockFull st next env decs res h

/-- Flapjack helper: the source evaluator's Eval dispatch preserves the FFI state. -/
private theorem doEvalResFfi {σ β : Type} (values : List Value) (st decoded : State σ)
    (res : Result (SemEnv Value × List Dec) β)
    (h : doEvalRes (β := β) values st = (decoded, res)) : decoded.ffi = st.ffi := by
  cases hdoEval : doEval values st.evalState with
  | none =>
    simp only [doEvalRes, hdoEval, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl
  | some r =>
    obtain ⟨env, decs, evalState⟩ := r
    simp only [doEvalRes, hdoEval, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h
    rfl

/-- The application induction case. -/
theorem ffiIntroApp {σ : Type} (s : State σ) (env : SemEnv Value) (op : Op)
    (args : List AstHOL.Exp)
    (ih :
      (∀ middle outcome values pair callEnv body,
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .funApp ∧ doOpApp values.reverse = some pair ∧ pair = (callEnv, body) ∧
        middle.clock ≠ 0 → FfiExpsAt (decClock middle) callEnv [body]) ∧
      (∀ middle outcome values decoded decodedResult pair evalEnv decs,
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .evalOp ∧
        doEvalRes (β := Value) values.reverse middle = (decoded, decodedResult) ∧
        decodedResult = .val pair ∧ pair = (evalEnv, decs) ∧ decoded.clock ≠ 0 →
        FfiDecsAt (decClock decoded) evalEnv decs) ∧
      (∀ middle outcome values mode thunk pair callEnv body,
        evaluate s env args.reverse = (middle, outcome) ∧ outcome = .val values ∧
        getOpClass op = .force ∧ destThunk values.reverse middle.refs = .isThunk mode thunk ∧
        mode = .notEvaluated ∧ doOpApp [thunk, .conv none []] = some pair ∧
        pair = (callEnv, body) ∧ middle.clock ≠ 0 → FfiExpsAt (decClock middle) callEnv [body]) ∧
      FfiExpsAt s env args.reverse) : FfiExpsAt s env [.app op args] := by
  obtain ⟨callIH, evalIH, forceIH, argsIH⟩ := ih
  intro s' r hrun hffi herr τ nffi
  rw [evaluate, (fixClockEvaluate s env args.reverse []).1] at hrun
  cases argsRun : evaluate s env args.reverse with
  | mk middle argResult =>
    cases argResult with
    | err error =>
      rw [argsRun, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1,
        argsIH middle (.err error) argsRun hffi herr τ nffi]
    | val values =>
      rw [argsRun] at hrun
      simp only [] at hrun
      have hmonoArgs := evalIoMono s env args.reverse middle (.val values) argsRun
      cases opClass : getOpClass op with
      | simple =>
        rw [opClass] at hrun
        cases app : doApp (middle.refs, middle.ffi) op values.reverse with
        | none =>
          simp only [app, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have appFfi : doApp (middle.refs, nffi) op values.reverse = none :=
            doApp_none_ffi middle.refs middle.ffi op values.reverse nffi app
          have targetArgs := argsIH middle (.val values) argsRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
          simp only []
          rw [opClass]
          simp only [stateWithFfi]
          rw [appFfi, typeErrorExps]
        | some output =>
          obtain ⟨⟨refs, ffi⟩, result⟩ := output
          rw [app] at hrun
          simp only [] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have hffi' : ffi = s.ffi := hffi
          have hmonoApp := doApp_ioEventsMono middle.refs middle.ffi op values.reverse refs ffi
            result app
          have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoArgs hmonoApp hffi'
          have hffiEq : ffi = middle.ffi := by rw [hffi', hmid]
          rw [hffiEq] at app
          have appFfi : doApp (middle.refs, nffi) op values.reverse
              = some ((refs, nffi), result) :=
            doApp_ffi_unchanged middle.refs middle.ffi op values.reverse refs result app
              (fun outcome heq => herr outcome (by
                rw [heq]
                rfl)) nffi
          have targetArgs := argsIH middle (.val values) argsRun hmid
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
          simp only []
          rw [opClass]
          simp only [stateWithFfi]
          rw [appFfi]
      | funApp =>
        rw [opClass] at hrun
        cases app : doOpApp values.reverse with
        | none =>
          simp only [app, typeError, Prod.mk.injEq] at hrun
          obtain ⟨rfl, rfl⟩ := hrun
          have targetArgs := argsIH middle (.val values) argsRun hffi
            (fun outcome heq => by cases heq) τ nffi
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
          simp only []
          rw [opClass, app, typeErrorExps]
        | some pair =>
          obtain ⟨callEnv, body⟩ := pair
          rw [app] at hrun
          by_cases zeroClock : middle.clock = 0
          · have hclock : (stateWithFfi middle nffi).clock = 0 := zeroClock
            simp only [zeroClock, timeoutError] at hrun
            obtain ⟨rfl, rfl⟩ := hrun
            have targetArgs := argsIH s' (.val values) argsRun hffi
              (fun outcome heq => by cases heq) τ nffi
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
            simp only []
            rw [opClass, app]
            simp only []
            rw [ite_eq_left hclock]
            simp only [timeoutError]
          · have hclock : ¬((stateWithFfi middle nffi).clock = 0) := zeroClock
            simp only [zeroClock, ↓reduceIte] at hrun
            have hmonoCall := evalIoMono (decClock middle) callEnv [body] s' r hrun
            have hmid : middle.ffi = s.ffi := ffiMidEqOfMono hmonoArgs hmonoCall hffi
            have targetCall := callIH middle (.val values) values (callEnv, body) callEnv body
              ⟨argsRun, rfl, opClass, app, rfl, zeroClock⟩ s' r hrun
              (hffi.trans hmid.symm) herr τ nffi
            have targetArgs := argsIH middle (.val values) argsRun hmid
              (fun outcome heq => by cases heq) τ nffi
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
            simp only []
            rw [opClass, app]
            simp only []
            rw [ite_eq_right hclock]
            exact targetCall
      | force =>
        rw [opClass] at hrun
        cases thunk : destThunk values.reverse middle.refs with
        | badRef =>
          simp only [thunk, typeError] at hrun
          have hstate : middle = s' := congrArg Prod.fst hrun
          have hres : .err (.abort .typeError) = r := congrArg Prod.snd hrun
          have targetArgs := argsIH middle (.val values) argsRun (hstate ▸ hffi)
            (fun outcome heq => by cases heq) τ nffi
          have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs = .badRef :=
            thunk
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
          simp only []
          rw [opClass]
          simp only []
          rw [thunkFfi]
          simp only []
          rw [typeErrorExps]
          rw [← hstate, ← hres]
        | notThunk =>
          simp only [thunk, typeError] at hrun
          have hstate : middle = s' := congrArg Prod.fst hrun
          have hres : .err (.abort .typeError) = r := congrArg Prod.snd hrun
          have targetArgs := argsIH middle (.val values) argsRun (hstate ▸ hffi)
            (fun outcome heq => by cases heq) τ nffi
          have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs = .notThunk :=
            thunk
          rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
          simp only []
          rw [opClass]
          simp only []
          rw [thunkFfi]
          simp only []
          rw [typeErrorExps]
          rw [← hstate, ← hres]
        | isThunk mode value =>
          cases mode with
          | evaluated =>
            rw [thunk] at hrun
            simp only [] at hrun
            have hstate : middle = s' := congrArg Prod.fst hrun
            have hres : .val [value] = r := congrArg Prod.snd hrun
            have targetArgs := argsIH middle (.val values) argsRun (hstate ▸ hffi)
              (fun outcome heq => by cases heq) τ nffi
            have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs
                = .isThunk .evaluated value := thunk
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
            simp only []
            rw [opClass]
            simp only []
            rw [thunkFfi]
            rw [← hstate, ← hres]
          | notEvaluated =>
            rw [thunk] at hrun
            simp only [] at hrun
            cases app : doOpApp [value, .conv none []] with
            | none =>
              simp only [app, typeError] at hrun
              have hstate : middle = s' := congrArg Prod.fst hrun
              have hres : .err (.abort .typeError) = r := congrArg Prod.snd hrun
              have targetArgs := argsIH middle (.val values) argsRun (hstate ▸ hffi)
                (fun outcome heq => by cases heq) τ nffi
              have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs
                  = .isThunk .notEvaluated value := thunk
              rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
              simp only []
              rw [opClass]
              simp only []
              rw [thunkFfi]
              simp only []
              rw [app]
              simp only []
              rw [typeErrorExps]
              rw [← hstate, ← hres]
            | some pair =>
              obtain ⟨callEnv, body⟩ := pair
              rw [app] at hrun
              by_cases zeroClock : middle.clock = 0
              · have hclock : (stateWithFfi middle nffi).clock = 0 := zeroClock
                simp only [zeroClock, timeoutError] at hrun
                have hstate : middle = s' := congrArg Prod.fst hrun
                have hres : .err (.abort .timeoutError) = r := congrArg Prod.snd hrun
                have targetArgs := argsIH middle (.val values) argsRun (hstate ▸ hffi)
                  (fun outcome heq => by cases heq) τ nffi
                have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs
                    = .isThunk .notEvaluated value := thunk
                rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                simp only []
                rw [opClass]
                simp only []
                rw [thunkFfi]
                simp only []
                rw [app]
                simp only []
                rw [ite_eq_left hclock]
                simp only [timeoutError]
                rw [← hstate, ← hres]
              · have hclock : ¬((stateWithFfi middle nffi).clock = 0) := zeroClock
                simp only [zeroClock, ↓reduceIte] at hrun
                cases callRun : evaluate (decClock middle) callEnv [body] with
                | mk after callResult =>
                  cases callResult with
                  | err error =>
                    rw [callRun] at hrun
                    simp only [] at hrun
                    have hstate : after = s' := congrArg Prod.fst hrun
                    have hres : .err error = r := congrArg Prod.snd hrun
                    have hmonoCall := evalIoMono (decClock middle) callEnv [body]
                      after (.err error) callRun
                    have hmid : middle.ffi = s.ffi :=
                      ffiMidEqOfMono hmonoArgs hmonoCall (hstate ▸ hffi)
                    have hcallFfi : after.ffi = (decClock middle).ffi := by
                      rw [hstate, hffi, ← hmid]
                      rfl
                    have targetCall := forceIH middle (.val values) values .notEvaluated value
                      (callEnv, body) callEnv body
                      ⟨argsRun, rfl, opClass, thunk, rfl, app, rfl, zeroClock⟩ after (.err error)
                      callRun hcallFfi
                        (fun outcome heq => herr outcome (hres.symm ▸ heq)) τ nffi
                    have targetArgs := argsIH middle (.val values) argsRun hmid
                      (fun outcome heq => by cases heq) τ nffi
                    have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs
                        = .isThunk .notEvaluated value := thunk
                    rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                    simp only []
                    rw [opClass]
                    simp only []
                    rw [thunkFfi]
                    simp only []
                    rw [app]
                    simp only []
                    rw [ite_eq_right hclock]
                    rw [decClockStateWithFfi, targetCall]
                    rw [← hstate, ← hres]
                  | val newValues =>
                    rw [callRun] at hrun
                    simp only [] at hrun
                    cases updated : updateThunk values.reverse after.refs newValues with
                    | none =>
                      simp only [updated, typeError] at hrun
                      have hstate : after = s' := congrArg Prod.fst hrun
                      have hres : .err (.abort .typeError) = r := congrArg Prod.snd hrun
                      have hmonoCall := evalIoMono (decClock middle) callEnv [body]
                        after (.val newValues) callRun
                      have hmid : middle.ffi = s.ffi :=
                        ffiMidEqOfMono hmonoArgs hmonoCall (hstate ▸ hffi)
                      have hcallFfi : after.ffi = (decClock middle).ffi := by
                        rw [hstate, hffi, ← hmid]
                        rfl
                      have targetCall := forceIH middle (.val values) values .notEvaluated value
                        (callEnv, body) callEnv body
                        ⟨argsRun, rfl, opClass, thunk, rfl, app, rfl, zeroClock⟩
                        after (.val newValues)
                        callRun hcallFfi (fun outcome heq => by cases heq) τ nffi
                      have targetArgs := argsIH middle (.val values) argsRun hmid
                        (fun outcome heq => by cases heq) τ nffi
                      have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs
                          = .isThunk .notEvaluated value := thunk
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                      simp only []
                      rw [opClass]
                      simp only []
                      rw [thunkFfi]
                      simp only []
                      rw [app]
                      simp only []
                      rw [ite_eq_right hclock]
                      rw [decClockStateWithFfi, targetCall]
                      simp only []
                      have updatedFfi : updateThunk values.reverse (stateWithFfi after nffi).refs
                          newValues = none := updated
                      rw [updatedFfi, typeErrorExps]
                      rw [← hstate, ← hres]
                    | some refs =>
                      rw [updated] at hrun
                      simp only [] at hrun
                      have hstate : { after with refs := refs } = s' := congrArg Prod.fst hrun
                      have hres : .val newValues = r := congrArg Prod.snd hrun
                      have hmonoCall := evalIoMono (decClock middle) callEnv [body]
                        after (.val newValues) callRun
                      have hffiAfter : after.ffi = s.ffi := by
                        rw [← hstate] at hffi
                        simpa using hffi
                      have hmid : middle.ffi = s.ffi :=
                        ffiMidEqOfMono hmonoArgs hmonoCall hffiAfter
                      have hcallFfi : after.ffi = (decClock middle).ffi := by
                        rw [hffiAfter, ← hmid]
                        rfl
                      have targetCall := forceIH middle (.val values) values .notEvaluated value
                        (callEnv, body) callEnv body
                        ⟨argsRun, rfl, opClass, thunk, rfl, app, rfl, zeroClock⟩
                        after (.val newValues)
                        callRun hcallFfi
                        (fun outcome heq => by cases heq) τ nffi
                      have targetArgs := argsIH middle (.val values) argsRun hmid
                        (fun outcome heq => by cases heq) τ nffi
                      have thunkFfi : destThunk values.reverse (stateWithFfi middle nffi).refs
                          = .isThunk .notEvaluated value := thunk
                      rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                      simp only []
                      rw [opClass]
                      simp only []
                      rw [thunkFfi]
                      simp only []
                      rw [app]
                      simp only []
                      have updatedFfi : updateThunk values.reverse (stateWithFfi after nffi).refs
                          newValues = some refs := updated
                      rw [ite_eq_right hclock]
                      rw [decClockStateWithFfi, targetCall]
                      simp only []
                      rw [updatedFfi]
                      simp only [stateWithFfi]
                      rw [← hstate, ← hres]

      | evalOp =>
        rw [opClass] at hrun
        rw [fixClockDoEvalRes] at hrun
        cases evalRun : doEvalRes (β := Value) values.reverse middle with
        | mk decoded decodedResult =>
          have hdecodedFfi : decoded.ffi = middle.ffi :=
            doEvalResFfi values.reverse middle decoded decodedResult evalRun
          cases decodedResult with
          | err error =>
            rw [evalRun] at hrun
            simp only [] at hrun
            have hstate : decoded = s' := congrArg Prod.fst hrun
            have hres : .err error = r := congrArg Prod.snd hrun
            have hffiMid : middle.ffi = s.ffi := by
              rw [← hdecodedFfi]
              exact hstate ▸ hffi
            have targetArgs := argsIH middle (.val values) argsRun hffiMid
              (fun outcome heq => by cases heq) τ nffi
            have evalFfi := doEvalResStateWithFfi values.reverse middle nffi decoded
              (.err error) evalRun
            rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
            simp only []
            rw [opClass, fixClockDoEvalRes]
            simp only []
            rw [evalFfi]
            simp only []
            rw [← hstate, ← hres]
          | val pair =>
            obtain ⟨evalEnv, decs⟩ := pair
            rw [evalRun] at hrun
            simp only [] at hrun
            by_cases zeroClock : decoded.clock = 0
            · have hclock : (stateWithFfi decoded nffi).clock = 0 := zeroClock
              simp only [zeroClock, timeoutError] at hrun
              have hstate : decoded = s' := congrArg Prod.fst hrun
              have hres : .err (.abort .timeoutError) = r := congrArg Prod.snd hrun
              have hffiMid : middle.ffi = s.ffi := by
                rw [← hdecodedFfi]
                exact hstate ▸ hffi
              have targetArgs := argsIH middle (.val values) argsRun hffiMid
                (fun outcome heq => by cases heq) τ nffi
              have evalFfi := doEvalResStateWithFfi values.reverse middle nffi decoded
                (.val (evalEnv, decs)) evalRun
              rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
              simp only []
              rw [opClass, fixClockDoEvalRes]
              simp only []
              rw [evalFfi]
              simp only []
              rw [ite_eq_left hclock]
              simp only [timeoutError]
              rw [← hstate, ← hres]
            · have hclock : ¬((stateWithFfi decoded nffi).clock = 0) := zeroClock
              simp only [zeroClock, ↓reduceIte] at hrun
              cases decsRun : evaluateDecs (decClock decoded) evalEnv decs with
              | mk next nextResult =>
                have hclockLe := evaluateDecsClock (decClock decoded) next evalEnv decs
                  nextResult decsRun
                have hmonoDecs := (evaluateIoEventsMonoImp (σ := σ) (τ := σ) (υ := σ)).2.2
                  (decClock decoded) evalEnv decs next nextResult decsRun
                have hmonoDecs' : ioEventsMonoHOL middle.ffi next.ffi := by
                  rw [← hdecodedFfi]
                  exact hmonoDecs
                have evalFfi := doEvalResStateWithFfi values.reverse middle nffi decoded
                  (.val (evalEnv, decs)) evalRun
                cases nextResult with
                | val newEnv =>
                  cases declRun : declareEnv next.evalState (extendDecEnv newEnv evalEnv) with
                  | none =>
                    rw [decsRun] at hrun
                    simp only [fixClock, Nat.min_eq_left hclockLe, declRun, typeError] at hrun
                    have hstate : next = s' := congrArg Prod.fst hrun
                    have hres : .err (.abort .typeError) = r := congrArg Prod.snd hrun
                    have hffiNext : next.ffi = s.ffi := by
                      rw [hstate]
                      exact hffi
                    have hmid := ffiMidEqOfMono hmonoArgs hmonoDecs' hffiNext
                    have hdecsFfi : next.ffi = (decClock decoded).ffi := by
                      rw [hffiNext, ← hmid, ← hdecodedFfi]
                      rfl
                    have targetDecs := evalIH middle (.val values) values decoded
                      (.val (evalEnv, decs)) (evalEnv, decs) evalEnv decs
                      ⟨argsRun, rfl, opClass, evalRun, rfl, rfl, zeroClock⟩ next (.val newEnv)
                      decsRun hdecsFfi (fun outcome heq => by cases heq) τ nffi
                    have targetArgs := argsIH middle (.val values) argsRun hmid
                      (fun outcome heq => by cases heq) τ nffi
                    have declFfi : declareEnv (stateWithFfi next nffi).evalState
                        (extendDecEnv newEnv evalEnv) = none := declRun
                    rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                    simp only []
                    rw [opClass, fixClockDoEvalRes]
                    simp only []
                    rw [evalFfi]
                    simp only []
                    rw [ite_eq_right hclock]
                    rw [decClockStateWithFfi, targetDecs]
                    rw [fixClockStateWithFfi (decClock decoded) nffi next
                      (.val newEnv : Result (SemEnv Value) Value) hclockLe]
                    simp only []
                    rw [declFfi]
                    simp only []
                    rw [typeErrorExps]
                    rw [← hstate, ← hres]
                  | some declared =>
                    obtain ⟨value, evalState⟩ := declared
                    rw [decsRun] at hrun
                    simp only [fixClock, Nat.min_eq_left hclockLe] at hrun
                    rw [declRun] at hrun
                    simp only [] at hrun
                    have hstate : { next with
                        evalState := resetEnvGeneration middle.evalState evalState } = s' :=
                      congrArg Prod.fst hrun
                    have hres : .val [value] = r := congrArg Prod.snd hrun
                    have hffiNext : next.ffi = s.ffi := by
                      rw [← hstate] at hffi
                      simpa using hffi
                    have hmid := ffiMidEqOfMono hmonoArgs hmonoDecs' hffiNext
                    have hdecsFfi : next.ffi = (decClock decoded).ffi := by
                      rw [hffiNext, ← hmid, ← hdecodedFfi]
                      rfl
                    have targetDecs := evalIH middle (.val values) values decoded
                      (.val (evalEnv, decs)) (evalEnv, decs) evalEnv decs
                      ⟨argsRun, rfl, opClass, evalRun, rfl, rfl, zeroClock⟩ next (.val newEnv)
                      decsRun hdecsFfi (fun outcome heq => by cases heq) τ nffi
                    have targetArgs := argsIH middle (.val values) argsRun hmid
                      (fun outcome heq => by cases heq) τ nffi
                    have declFfi : declareEnv (stateWithFfi next nffi).evalState
                        (extendDecEnv newEnv evalEnv) = some (value, evalState) := declRun
                    rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                    simp only []
                    rw [opClass, fixClockDoEvalRes]
                    simp only []
                    rw [evalFfi]
                    simp only []
                    rw [ite_eq_right hclock]
                    rw [decClockStateWithFfi, targetDecs]
                    rw [fixClockStateWithFfi (decClock decoded) nffi next
                      (.val newEnv : Result (SemEnv Value) Value) hclockLe]
                    simp only []
                    rw [declFfi]
                    simp only [stateWithFfi]
                    rw [← hstate, ← hres]
                | err error =>
                  cases error with
                  | abort err =>
                    rw [decsRun] at hrun
                    simp only [fixClock, Nat.min_eq_left hclockLe] at hrun
                    have hstate : next = s' := congrArg Prod.fst hrun
                    have hres : .err (.abort err) = r := congrArg Prod.snd hrun
                    have hffiNext : next.ffi = s.ffi := by
                      rw [hstate]
                      exact hffi
                    have hmid := ffiMidEqOfMono hmonoArgs hmonoDecs' hffiNext
                    have hdecsFfi : next.ffi = (decClock decoded).ffi := by
                      rw [hffiNext, ← hmid, ← hdecodedFfi]
                      rfl
                    have targetDecs := evalIH middle (.val values) values decoded
                      (.val (evalEnv, decs)) (evalEnv, decs) evalEnv decs
                      ⟨argsRun, rfl, opClass, evalRun, rfl, rfl, zeroClock⟩ next (.err (.abort err))
                      decsRun hdecsFfi
                      (resultErrNeFfiError (.abort err)
                        (fun outcome heq => herr outcome (hres.symm ▸ heq))) τ nffi
                    have targetArgs := argsIH middle (.val values) argsRun hmid
                      (fun outcome heq => by cases heq) τ nffi
                    rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                    simp only []
                    rw [opClass, fixClockDoEvalRes]
                    simp only []
                    rw [evalFfi]
                    simp only []
                    rw [ite_eq_right hclock]
                    rw [decClockStateWithFfi, targetDecs]
                    rw [fixClockStateWithFfi (decClock decoded) nffi next
                      (.err (.abort err) : Result (SemEnv Value) Value) hclockLe]
                    simp only []
                    rw [← hstate, ← hres]
                  | raise value =>
                    rw [decsRun] at hrun
                    simp only [fixClock, Nat.min_eq_left hclockLe] at hrun
                    have hstate : { next with
                        evalState := resetEnvGeneration middle.evalState next.evalState } = s' :=
                      congrArg Prod.fst hrun
                    have hres : .err (.raise value) = r := congrArg Prod.snd hrun
                    have hffiNext : next.ffi = s.ffi := by
                      rw [← hstate] at hffi
                      simpa using hffi
                    have hmid := ffiMidEqOfMono hmonoArgs hmonoDecs' hffiNext
                    have hdecsFfi : next.ffi = (decClock decoded).ffi := by
                      rw [hffiNext, ← hmid, ← hdecodedFfi]
                      rfl
                    have targetDecs := evalIH middle (.val values) values decoded
                      (.val (evalEnv, decs)) (evalEnv, decs) evalEnv decs
                      ⟨argsRun, rfl, opClass, evalRun, rfl, rfl, zeroClock⟩
                      next (.err (.raise value))
                      decsRun hdecsFfi
                      (resultErrNeFfiError (.raise value)
                        (fun outcome heq => herr outcome (hres.symm ▸ heq))) τ nffi
                    have targetArgs := argsIH middle (.val values) argsRun hmid
                      (fun outcome heq => by cases heq) τ nffi
                    rw [evaluate, (fixClockEvaluate _ _ args.reverse []).1, targetArgs]
                    simp only []
                    rw [opClass, fixClockDoEvalRes]
                    simp only []
                    rw [evalFfi]
                    simp only []
                    rw [ite_eq_right hclock]
                    rw [decClockStateWithFfi, targetDecs]
                    rw [fixClockStateWithFfi (decClock decoded) nffi next
                      (.err (.raise value) : Result (SemEnv Value) Value) hclockLe]
                    simp only []
                    simp only [stateWithFfi]
                    rw [← hstate, ← hres]

/-- Replacing the FFI state preserves any source evaluation whose FFI is
unchanged and whose result is not an FFI error. Evaluation inherits the
rational-cut real-number assumption (SOUNDNESS item 8). The HOL proof is 25
lines; this port states one induction case per constructor and is about 40x,
disclosed per Q27. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_ffi_intro"]
theorem evaluateFfiIntro {σ : Type} :
    (∀ (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp)
      (s' : State σ) (r : Result (List Value) Value),
      (evaluate s env es = (s', r) ∧ s'.ffi = s.ffi ∧
        (∀ outcome : HolFinalEvent,
          r ≠ .err (.abort (.ffiError outcome)))) →
      ∀ (τ : Type) (nffi : HolFfiState τ),
        evaluate (stateWithFfi s nffi) env es = (stateWithFfi s' nffi, r)) ∧
    (∀ (s : State σ) (env : SemEnv Value) (value : Value)
      (clauses : List (Pat × AstHOL.Exp)) (err : Value)
      (s' : State σ) (r : Result (List Value) Value),
      (evaluateMatch s env value clauses err = (s', r) ∧ s'.ffi = s.ffi ∧
        (∀ outcome : HolFinalEvent,
          r ≠ .err (.abort (.ffiError outcome)))) →
      ∀ (τ : Type) (nffi : HolFfiState τ),
        evaluateMatch (stateWithFfi s nffi) env value clauses err
          = (stateWithFfi s' nffi, r)) ∧
    (∀ (s : State σ) (env : SemEnv Value) (ds : List Dec)
      (s' : State σ) (r : Result (SemEnv Value) Value),
      (evaluateDecs s env ds = (s', r) ∧ s'.ffi = s.ffi ∧
        (∀ outcome : HolFinalEvent,
          r ≠ .err (.abort (.ffiError outcome)))) →
      ∀ (τ : Type) (nffi : HolFfiState τ),
        evaluateDecs (stateWithFfi s nffi) env ds = (stateWithFfi s' nffi, r)) := by
  have hcur :
      (∀ (s : State σ) (env : SemEnv Value) (es : List AstHOL.Exp), FfiExpsAt s env es) ∧
      (∀ (s : State σ) (env : SemEnv Value) (v : Value)
        (rows : List (Pat × AstHOL.Exp)) (err : Value), FfiMatchAt s env v rows err) ∧
      (∀ (s : State σ) (env : SemEnv Value) (ds : List Dec), FfiDecsAt s env ds) := by
    apply fullEvaluateInd (FfiExpsAt (σ := σ)) (FfiMatchAt (σ := σ))
      (FfiDecsAt (σ := σ))
    exact ⟨ffiIntroExpsNil, ffiIntroExpsCons, ffiIntroLit, ffiIntroRaise, ffiIntroHandle,
      ffiIntroCon, ffiIntroVar, ffiIntroFn, ffiIntroApp, ffiIntroLog, ffiIntroIf,
      ffiIntroMat, ffiIntroLet, ffiIntroLetrec, ffiIntroTannot, ffiIntroLannot,
      ffiIntroMatchNil, ffiIntroMatchCons, ffiIntroDecsNil, ffiIntroDecsCons,
      ffiIntroDlet, ffiIntroDletrec, ffiIntroDtype, ffiIntroDtabbrev,
      ffiIntroDenv, ffiIntroDexn, ffiIntroDmod, ffiIntroDlocal⟩
  refine ⟨?_, ?_, ?_⟩
  · intro s env es s' r h τ nffi
    obtain ⟨hrun, hffi, herr⟩ := h
    exact hcur.1 s env es s' r hrun hffi herr τ nffi
  · intro s env value clauses err s' r h τ nffi
    obtain ⟨hrun, hffi, herr⟩ := h
    exact hcur.2.1 s env value clauses err s' r hrun hffi herr τ nffi
  · intro s env ds s' r h τ nffi
    obtain ⟨hrun, hffi, herr⟩ := h
    exact hcur.2.2 s env ds s' r hrun hffi herr τ nffi

/-- Replacing the FFI, the stamps, the Eval state and the clock together
preserves an evaluation that leaves those components unchanged. HOL composes
`evaluate_ffi_intro`, `evaluate_set_next_stamps`, `eval_no_eval_simulation`
and a final record equality; the port follows the same composition.
Q27 disclosure: HOL's proof is about 20 lines; this proof is about 1.6x. -/
@[hol "cakeml/semantics/proofs/evaluatePropsScript.sml" "evaluate_ffi_etc_intro"]
theorem evaluateFfiEtcIntro {σ τ : Type} (s : State τ) :
    ∀ (s0 : State σ) (env : SemEnv Value) (xs : List AstHOL.Exp) (s1 : State σ)
      (res : Result (List Value) Value),
      evaluate s0 env xs = (s1, res) ∧
      (∀ outcome : HolFinalEvent, res ≠ .err (.abort (.ffiError outcome))) ∧
      s1.ffi = s0.ffi ∧
      s1.nextTypeStamp = s0.nextTypeStamp ∧
      s1.nextExnStamp = s0.nextExnStamp ∧
      s0.evalState = none ∧
      res ≠ .err (.abort .typeError) ∧
      s.refs = s0.refs →
      ∃ ck1 ck2, evaluate { s with clock := ck1 } env xs
        = ({ s with refs := s1.refs, clock := ck2 }, res) := by
  rintro s0 env xs s1 res ⟨hrun, hffiErr, hffiEq, htsEq, hesEq, hstateEq, htypeErr, hrefsEq⟩
  let sA : State τ := stateWithFfi s0 s.ffi
  let sA' : State τ := stateWithFfi s1 s.ffi
  let sB : State τ := { sA with nextTypeStamp := s.nextTypeStamp }
  let sB' : State τ := { sA' with nextTypeStamp := s.nextTypeStamp }
  let sC : State τ := { sB with nextExnStamp := s.nextExnStamp }
  let sC' : State τ := { sB' with nextExnStamp := s.nextExnStamp }
  have hA : evaluate sA env xs = (sA', res) :=
    evaluateFfiIntro.1 s0 env xs s1 res ⟨hrun, hffiEq, hffiErr⟩ τ s.ffi
  have htsRun : evaluate sB env xs = (sB', res) :=
    ((evaluateSetNextStamps.1 sA env xs) sA' res hA).1 htsEq s.nextTypeStamp
  have hesRun : evaluate sC env xs = (sC', res) :=
    ((evaluateSetNextStamps.1 sB env xs) sB' res htsRun).2 hesEq s.nextExnStamp
  have hstateC : sC.evalState = none := hstateEq
  have hnoEval := (eval_no_eval_simulation (F := τ) s.evalState).1 sC env xs sC' res
    ⟨hesRun, hstateC, htypeErr⟩
  refine ⟨s0.clock, s1.clock, ?_⟩
  have hInit : ({ s with clock := s0.clock } : State τ) = { sC with evalState := s.evalState } := by
    simp only [sC, sB, sA, stateWithFfi]
    simp [hrefsEq]
  have hFin : ({ s with refs := s1.refs, clock := s1.clock } : State τ)
      = { sC' with evalState := s.evalState } := by
    simp only [sC', sB', sA', stateWithFfi]
  rw [hInit, hFin]
  exact hnoEval.2
