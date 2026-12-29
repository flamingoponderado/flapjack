module

public import Flapjack.Pancake.Parser.PanPEG.Wellformed
public import Flapjack.Pancake.Parser.PanPEG.Rule
public import Flapjack.CakeParser.PegExecCorrect

@[expose] public section

/-! Flapjack infrastructure: a computable fuel-free runner for the Pancake PEG.
It has no standalone HOL original; the agreement theorems below relate it to the
tagged `pegExec` and `parse` definitions using `PEG_wellformed`. -/

namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open Flapjack.CakeParser (HolKont HolEvalCase coreStep coreloop pegExec
  coreloopTotal holPoplistval)
open PancakeNT

attribute [local instance] Classical.propDecidable

/-- Computable source-position order matching `locnLe`. -/
def locnLeBool : Locn → Locn → Bool
  | .unknownPt, _ => true
  | _, .unknownPt => false
  | _, .eofPt => true
  | .eofPt, _ => false
  | .posn r1 c1, .posn r2 c2 => (r1 < r2) || (r1 == r2 && c1 ≤ c2)

private theorem locnLe_iff_bool (l1 l2 : Locn) :
    locnLe l1 l2 ↔ locnLeBool l1 l2 = true := by
  cases l1
  all_goals cases l2
  all_goals simp [locnLe, locnLeBool, locnRow, locnCol]
  omega

/-- Computable span order matching `locsLe`. -/
def locsLeBool (a b : Locs) : Bool :=
  match a, b with
  | .locs l1 _, .locs l2 _ => locnLeBool l1 l2

private theorem locsLe_iff_bool (a b : Locs) :
    locsLe a b ↔ locsLeBool a b = true := by
  cases a with
  | locs l1 _ =>
      cases b with
      | locs l2 _ => exact locnLe_iff_bool l1 l2

/-- Computable maximum-error choice matching the tagged `maxErr`. -/
def maxErrComputable {ε : Type} (a b : Locs × ε) : Locs × ε :=
  if locsLeBool a.1 b.1 then b else a

private theorem maxErrComputable_eq {ε : Type} (a b : Locs × ε) :
    maxErrComputable a b = maxErr a b := by
  classical
  unfold maxErr maxErrComputable
  by_cases h : locsLe a.1 b.1
  · have hb : locsLeBool a.1 b.1 = true := (locsLe_iff_bool _ _).1 h
    simp [h, hb]
  · have hb : locsLeBool a.1 b.1 = false := by
      cases hb : locsLeBool a.1 b.1 with
      | false => rfl
      | true => exact absurd ((locsLe_iff_bool _ _).2 hb) h
    simp [h, hb]

private theorem optmax_maxErrComputable {ε : Type} (a b : Option (Locs × ε)) :
    optmax maxErrComputable a b = optmax maxErr a b := by
  cases a with
  | none =>
      cases b with
      | none => rfl
      | some y => rfl
  | some x =>
      cases b with
      | none => rfl
      | some y => exact congrArg some (maxErrComputable_eq x y)

private theorem ite_locsLe_eq {α : Type} (l1 l2 : Locs) (x y : α) :
    (if locsLeBool l1 l2 then x else y) = (if locsLe l1 l2 then x else y) := by
  classical
  by_cases h : locsLe l1 l2
  · have hb : locsLeBool l1 l2 = true := (locsLe_iff_bool _ _).1 h
    simp [h, hb]
  · have hb : locsLeBool l1 l2 = false := by
      cases hb : locsLeBool l1 l2 with
      | false => rfl
      | true => exact absurd ((locsLe_iff_bool _ _).2 hb) h
    simp [h, hb]

/-- Computable copy of the PEG machine step function, replacing the classical
`maxErr`/`locsLe` decisions by their computable twins. The nonterminal rule is
supplied by a separate lookup function so the executable runner can use the
direct dispatch `pancakeRuleSym` without changing the tagged grammar. -/
def coreStepComputableWith {α β γ ε : Type} (G : Peg α β γ ε)
    (ruleLookup : Sum β Nat → Option (PegSym α β γ ε)) :
    HolEvalCase α β γ ε → HolEvalCase α β γ ε
  | .ev (.empty v) i r eo errs k _ => .ap k i (some v :: r) eo errs
  | .ev (.any tf) i r eo errs k fk =>
    match i with
    | [] =>
      let err := (eof, G.anyEof)
      .ap fk i r (optmax maxErrComputable eo (some err)) (err :: errs)
    | h :: t => .ap k t (some (tf h) :: r) eo errs
  | .ev (.tok P tf2) i r eo errs k fk =>
    match i with
    | [] =>
      let err := (eof, G.tokEof)
      .ap fk i r (optmax maxErrComputable eo (some err)) (err :: errs)
    | h :: t =>
      if P h.1 = true then .ap k t (some (tf2 h) :: r) eo errs
      else
        let err := (sloc i, G.tokFalse)
        .ap fk i r (optmax maxErrComputable eo (some err)) (err :: errs)
  | .ev (.nt n tf3) i r eo errs k fk =>
    match ruleLookup n with
    | some rule => .ev rule i r eo errs (.appf1 tf3 k) fk
    | none => .looped
  | .ev (.seq e1 e2 f) i r eo errs k fk =>
    .ev e1 i r eo errs
      (.restoreEO eo (.ksym e2 (.appf2 f k) (.cmpEO eo (.returnTo i r fk)))) fk
  | .ev (.choice e1 e2 cf) i r eo errs k fk =>
    .ev e1 i r eo errs (.appf1 (fun x => cf (Sum.inl x)) k)
      (.returnTo i r
        (.ksym e2 (.dropErr (.appf1 (fun x => cf (Sum.inr x)) k)) (.cmpErrs fk)))
  | .ev (.rpt e lf) i r eo errs k _ =>
    .ev e i (none :: r) eo errs (.restoreEO eo (.listsym e lf k)) (.poplist lf k)
  | .ev (.not e v) i r eo errs k fk =>
    .ev e i r eo errs
      (.restoreEO eo (.returnTo i r (.addErr (sloc i) G.notFail fk)))
      (.restoreEO eo (.returnTo i (some v :: r) (.dropErr k)))
  | .ev (.error err) i r eo errs _ fk =>
    let err' := (sloc i, err)
    .ap fk i r (optmax maxErrComputable eo (some err')) (err' :: errs)
  | .ap .done _ [] _ _ => .looped
  | .ap .done _ (none :: _) _ _ => .looped
  | .ap .done i (some rv :: _) eo _ => .result (.success i rv eo)
  | .ap .failed _ _ _ [] => .looped
  | .ap .failed _ _ _ ((l, e) :: _) => .result (.failure l e)
  | .ap (.dropErr _) _ _ _ [] => .looped
  | .ap (.dropErr k) i r eo (_ :: t) => .ap k i r eo t
  | .ap (.addErr l e k) i r eo errs =>
    .ap k i r (optmax maxErrComputable eo (some (l, e))) ((l, e) :: errs)
  | .ap (.cmpErrs _) _ _ _ [] => .looped
  | .ap (.cmpErrs _) _ _ _ [_] => .looped
  | .ap (.cmpErrs k) i r eo ((l2, er2) :: (l1, er1) :: rest) =>
    .ap k i r eo
      ((if locsLeBool l1 l2 then (l2, er2) else (l1, er1)) :: rest)
  | .ap (.cmpEO _ _) _ _ _ [] => .looped
  | .ap (.cmpEO eo1 k) i r _ ((l, err) :: rest) =>
    .ap k i r (optmax maxErrComputable eo1 (some (l, err))) ((l, err) :: rest)
  | .ap (.ksym e k fk) i r eo errs => .ev e i r eo errs k fk
  | .ap (.appf1 f1 k) i (some v :: r) eo errs => .ap k i (some (f1 v) :: r) eo errs
  | .ap (.appf1 _ _) _ _ _ _ => .looped
  | .ap (.appf2 f2 k) i (some v1 :: some v2 :: r) eo errs =>
    .ap k i (some (f2 v2 v1) :: r) eo errs
  | .ap (.appf2 _ _) _ _ _ _ => .looped
  | .ap (.returnTo i r k) _ _ eo errs => .ap k i r eo errs
  | .ap (.restoreEO eo k) i r _ errs => .ap k i r eo errs
  | .ap (.listsym e f k) i r eo errs =>
    .ev e i r eo errs (.restoreEO eo (.listsym e f k)) (.poplist f k)
  | .ap (.poplist _ _) _ _ _ [] => .looped
  | .ap (.poplist f k) i r eo (_ :: errs) => .ap k i (holPoplistval f r) eo errs
  | .result r => .result r
  | .looped => .looped

private theorem coreStepComputableWith_eq {α β γ ε : Type} (G : Peg α β γ ε)
    (ruleLookup : Sum β Nat → Option (PegSym α β γ ε))
    (hrule : ruleLookup = fun n => G.rules.lookup n) :
    coreStepComputableWith G ruleLookup = coreStep G := by
  funext st
  cases st with
  | ev e i r eo errs k fk =>
      cases e with
      | empty v => rfl
      | any tf =>
          cases i with
          | nil =>
              simp [coreStepComputableWith, coreStep, optmax_maxErrComputable]
          | cons h t => rfl
      | tok P tf2 =>
          cases i with
          | nil =>
              simp [coreStepComputableWith, coreStep, optmax_maxErrComputable]
          | cons h t =>
              by_cases hp : P h.1 = true
              · simp [coreStepComputableWith, coreStep, hp]
              · simp [coreStepComputableWith, coreStep, hp, optmax_maxErrComputable]
      | nt n tf3 =>
          simp [coreStepComputableWith, coreStep, hrule]
          rfl
      | seq e1 e2 f => rfl
      | choice e1 e2 cf => rfl
      | rpt e lf => rfl
      | not e v => rfl
      | error err =>
          simp [coreStepComputableWith, coreStep, optmax_maxErrComputable]
  | ap k0 i r eo errs =>
      cases k0 with
      | done =>
          cases r with
          | nil => rfl
          | cons rv rs =>
              cases rv with
              | none => rfl
              | some rv => rfl
      | failed =>
          cases errs with
          | nil => rfl
          | cons e es =>
              cases e with
              | mk l err => rfl
      | dropErr k =>
          cases errs with
          | nil => rfl
          | cons e es => rfl
      | addErr l e k =>
          simp [coreStepComputableWith, coreStep, optmax_maxErrComputable]
      | cmpErrs k =>
          cases errs with
          | nil => rfl
          | cons e es =>
              cases es with
              | nil => rfl
              | cons e2 rest =>
                  cases e with
                  | mk l2 er2 =>
                      cases e2 with
                      | mk l1 er1 =>
                          simp [coreStepComputableWith, coreStep, ite_locsLe_eq]
      | cmpEO eo1 k =>
          cases errs with
          | nil => rfl
          | cons e rest =>
              cases e with
              | mk l err =>
                  simp [coreStepComputableWith, coreStep, optmax_maxErrComputable]
      | ksym e k fk => rfl
      | appf1 f1 k =>
          cases r with
          | nil => rfl
          | cons v vs =>
              cases v with
              | none => rfl
              | some v => rfl
      | appf2 f2 k =>
          cases r with
          | nil => rfl
          | cons v1 rest1 =>
              cases v1 with
              | none => rfl
              | some v1 =>
                  cases rest1 with
                  | nil => rfl
                  | cons v2 rest2 =>
                      cases v2 with
                      | none => rfl
                      | some v2 => rfl
      | returnTo i' r' k => rfl
      | restoreEO eo' k => rfl
      | listsym e f k => rfl
      | poplist f k =>
          cases errs with
          | nil => rfl
          | cons e errs' =>
              simp [coreStepComputableWith, coreStep, holPoplistval]
  | result r => rfl
  | looped => rfl

/-- Computable Pancake PEG step using the direct rule dispatch. -/
def coreStepPancake :
    HolEvalCase Token PancakeNT (List (ParseTree Token PancakeNT Locs))
      (List HolChar) →
    HolEvalCase Token PancakeNT (List (ParseTree Token PancakeNT Locs))
      (List HolChar) :=
  coreStepComputableWith pancakePeg pancakeRuleSym

private theorem coreStepPancake_eq :
    coreStepPancake = coreStep pancakePeg := by
  unfold coreStepPancake
  exact coreStepComputableWith_eq pancakePeg pancakeRuleSym pancakeRuleSym_eq

/-- Whether a machine state is a finished parse result. -/
def isResult {α β γ ε : Type} : HolEvalCase α β γ ε → Bool
  | .result _ => true
  | _ => false

theorem exists_iterate_step {α β γ ε : Type}
    (step : HolEvalCase α β γ ε → HolEvalCase α β γ ε)
    (st : HolEvalCase α β γ ε)
    (h : ∃ n, isResult ((step)^[n] st) = true)
    (hst : isResult st = false) :
    ∃ n, isResult ((step)^[n] (step st)) = true := by
  obtain ⟨n, hn⟩ := h
  cases n with
  | zero =>
      simp only [Function.iterate_zero, id_eq] at hn
      rw [hst] at hn
      exact Bool.noConfusion hn
  | succ n =>
      refine ⟨n, ?_⟩
      simpa only [Function.iterate_succ_apply] using hn

theorem find_step_lt {α β γ ε : Type}
    (step : HolEvalCase α β γ ε → HolEvalCase α β γ ε)
    (st : HolEvalCase α β γ ε)
    (h : ∃ n, isResult ((step)^[n] st) = true)
    (hst : isResult st = false) :
    Nat.find (exists_iterate_step step st h hst) < Nat.find h := by
  let hq := exists_iterate_step step st h hst
  have hp0 : ¬ isResult ((step)^[0] st) = true := by
    simp only [Function.iterate_zero, id_eq]
    intro htrue
    rw [hst] at htrue
    exact Bool.noConfusion htrue
  have hpos : 0 < Nat.find h := (Nat.find_pos h).2 hp0
  have hqk : isResult ((step)^[Nat.find h - 1] (step st)) = true := by
    have hp := Nat.find_spec h
    have hiter : (step)^[Nat.find h - 1] (step st) =
        (step)^[Nat.find h] st := by
      rw [← Function.iterate_succ_apply]
      have hm : (Nat.find h - 1).succ = Nat.find h := by omega
      rw [hm]
    rw [hiter]
    exact hp
  have hle : Nat.find hq ≤ Nat.find h - 1 := Nat.find_min' hq hqk
  change Nat.find hq < Nat.find h
  omega

/-- Run the Pancake PEG machine until it reaches a result, where the erased
proof argument supplies termination without a fuel bound. -/
def runCoreUntil {α β γ ε : Type}
    (step : HolEvalCase α β γ ε → HolEvalCase α β γ ε) :
    (st : HolEvalCase α β γ ε) →
      (h : ∃ n, isResult ((step)^[n] st) = true) →
      HolEvalCase α β γ ε
  | .result r, _ => .result r
  | .looped, _ => .looped
  | .ev e i r eo errs k fk, h =>
      runCoreUntil step (step (.ev e i r eo errs k fk))
        (exists_iterate_step step (.ev e i r eo errs k fk) h rfl)
  | .ap k i r eo errs, h =>
      runCoreUntil step (step (.ap k i r eo errs))
        (exists_iterate_step step (.ap k i r eo errs) h rfl)
  termination_by st h => Nat.find h
  decreasing_by
    all_goals apply find_step_lt
    all_goals rfl

private theorem iterate_fixed {α : Type} {f : α → α} {x : α}
    (hx : f x = x) (n : Nat) : (f)^[n] x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply, hx]
      exact ih

/-- Machine state for the top-level declaration-list parse. -/
def topState (s : List (Token × Locs)) :
    HolEvalCase Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) (List HolChar) :=
  .ev (mknt TopDecListNT) s [] none [] .done .failed

private theorem runCoreUntil_of_iterate_result {α β γ ε : Type}
    (step : HolEvalCase α β γ ε → HolEvalCase α β γ ε)
    (hlooped : step .looped = .looped)
    (hresult : ∀ r, step (.result r) = .result r)
    (res : PegResult (List (α × Locs)) γ ε) :
    ∀ (n : Nat) (st : HolEvalCase α β γ ε),
      (step)^[n] st = .result res →
      (h : ∃ k, isResult ((step)^[k] st) = true) →
        runCoreUntil step st h = .result res := by
  intro n
  induction n with
  | zero =>
      intro st hn h
      simp only [Function.iterate_zero, id_eq] at hn
      subst st
      simp only [runCoreUntil]
  | succ n ih =>
      intro st hn h
      rw [Function.iterate_succ_apply] at hn
      cases st with
      | result r =>
          rw [hresult r] at hn
          have hfix : (step)^[n] (.result r) = .result r :=
            iterate_fixed (hresult r) n
          rw [hfix] at hn
          injection hn with hpr
          rw [← hpr]
          simp only [runCoreUntil]
      | looped =>
          rw [hlooped] at hn
          have hfix : (step)^[n] .looped = .looped := iterate_fixed hlooped n
          rw [hfix] at hn
          cases hn
      | ev e i r eo errs k fk =>
          simp only [runCoreUntil]
          exact ih (step (.ev e i r eo errs k fk)) hn
            (exists_iterate_step step (.ev e i r eo errs k fk) h rfl)
      | ap k i r eo errs =>
          simp only [runCoreUntil]
          exact ih (step (.ap k i r eo errs)) hn
            (exists_iterate_step step (.ap k i r eo errs) h rfl)

private theorem exists_topState_iterate_result (s : List (Token × Locs)) :
    ∃ res : PegResult (List (Token × Locs))
        (List (ParseTree Token PancakeNT Locs)) (List HolChar),
      ∃ n : Nat,
        (coreStepPancake)^[n] (topState s) = .result res ∧
        coreloop pancakePeg (topState s) = some (.result res) := by
  obtain ⟨res, hcore⟩ := coreloopTotal pancakePeg s PEG_wellformed
  have hcore' : coreloop pancakePeg (topState s) = some (.result res) := by
    simpa [topState, pancakePeg] using hcore
  have hiter := hcore'
  unfold coreloop at hiter
  unfold holOWHILE at hiter
  dsimp only at hiter
  rw [Option.map_eq_some_iff] at hiter
  obtain ⟨n, _, hres⟩ := hiter
  refine ⟨res, n, ?_, hcore'⟩
  simpa only [coreStepPancake_eq] using hres

theorem exists_topState_isResult (s : List (Token × Locs)) :
    ∃ n, isResult ((coreStepPancake)^[n] (topState s)) = true := by
  obtain ⟨res, n, hiter, _⟩ := exists_topState_iterate_result s
  refine ⟨n, ?_⟩
  rw [hiter]
  rfl

/-- Executable PEG parse of the top-level declaration list, stepping until the
machine reaches a result. -/
def parseComputable (s : List (Token × Locs)) :
    Sum (ParseTree Token PancakeNT Locs) (List (MlString × Locs)) :=
  match runCoreUntil coreStepPancake (topState s) (exists_topState_isResult s) with
  | .result (.success [] [e] _) => .inl e
  | .result (.success _ _ _) =>
      .inr [(ofString "Parser could not consume all tokens", unknownLoc)]
  | .result (.failure loc msg) => .inr [(MlString.implode msg, loc)]
  | .looped => .inr [(ofString "PEG execution looped during parsing", unknownLoc)]
  | _ => .inr [(ofString "Unknown error during parsing", unknownLoc)]

/-- Flapjack infrastructure: the computable top-level parser agrees with the
tagged `parse` definition on every token list. -/
theorem parseComputable_eq_parse (s : List (Token × Locs)) :
    parseComputable s = parse s := by
  obtain ⟨res, n, hiter, hcore⟩ := exists_topState_iterate_result s
  have hrun : runCoreUntil coreStepPancake (topState s)
      (exists_topState_isResult s) = .result res :=
    runCoreUntil_of_iterate_result coreStepPancake rfl (fun _ => rfl) res n
      (topState s) hiter (exists_topState_isResult s)
  have hpeg : pegExec pancakePeg (mknt TopDecListNT) s [] none [] .done
      .failed = .result res := by
    unfold pegExec
    have hstate : topState s =
        HolEvalCase.ev (mknt TopDecListNT) s [] none [] .done .failed := rfl
    rw [← hstate, hcore]
  unfold parseComputable parse
  rw [hrun, hpeg]
  rfl

end Flapjack.Pancake.Parser
