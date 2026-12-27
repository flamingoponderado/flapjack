module

public import Flapjack.Pancake.Parser.PanPEG.Wellformed
public import Flapjack.CakeParser.PegExecCorrect

@[expose] public section

/-! Flapjack infrastructure: a computable fuel-bounded runner for the Pancake
PEG. It has no standalone HOL original; the agreement theorems below relate it
to the tagged `pegExec` and `parse` definitions using `PEG_wellformed`. -/

namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar
open Flapjack.CakeParser (HolKont HolEvalCase coreStep coreloop pegExec
  coreloopTotal coreloop_result coreloop_ev_step coreloop_ap_step holPoplistval)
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
`maxErr`/`locsLe` decisions by their computable twins. -/
def coreStepComputable {α β γ ε : Type} (G : Peg α β γ ε) :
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
    match G.rules.lookup n with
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

private theorem coreStepComputable_eq {α β γ ε : Type} (G : Peg α β γ ε) :
    coreStepComputable G = coreStep G := by
  funext st
  cases st with
  | ev e i r eo errs k fk =>
      cases e with
      | empty v => rfl
      | any tf =>
          cases i with
          | nil =>
              simp [coreStepComputable, coreStep, optmax_maxErrComputable]
          | cons h t => rfl
      | tok P tf2 =>
          cases i with
          | nil =>
              simp [coreStepComputable, coreStep, optmax_maxErrComputable]
          | cons h t =>
              by_cases hp : P h.1 = true
              · simp [coreStepComputable, coreStep, hp]
              · simp [coreStepComputable, coreStep, hp, optmax_maxErrComputable]
      | nt n tf3 =>
          cases hrule : G.rules.lookup n with
          | some rule => rfl
          | none => rfl
      | seq e1 e2 f => rfl
      | choice e1 e2 cf => rfl
      | rpt e lf => rfl
      | not e v => rfl
      | error err =>
          simp [coreStepComputable, coreStep, optmax_maxErrComputable]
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
          simp [coreStepComputable, coreStep, optmax_maxErrComputable]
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
                          simp [coreStepComputable, coreStep, ite_locsLe_eq]
      | cmpEO eo1 k =>
          cases errs with
          | nil => rfl
          | cons e rest =>
              cases e with
              | mk l err =>
                  simp [coreStepComputable, coreStep, optmax_maxErrComputable]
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
              simp [coreStepComputable, coreStep, holPoplistval]
  | result r => rfl
  | looped => rfl

/-- Run the Pancake PEG machine for at most `fuel` steps. -/
def runCoreFuel {α β γ ε : Type} (G : Peg α β γ ε) :
    Nat → HolEvalCase α β γ ε → HolEvalCase α β γ ε
  | 0, _ => .looped
  | n + 1, st =>
      match st with
      | .result _ => st
      | .looped => .looped
      | _ => runCoreFuel G n (coreStepComputable G st)

private theorem iterate_coreStepComputable_result {α β γ ε : Type}
    (G : Peg α β γ ε) (r : PegResult (List (α × Locs)) γ ε) (n : Nat) :
    (coreStepComputable G)^[n] (.result r) = .result r := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simp only [coreStepComputable]
      exact ih

private theorem iterate_coreStepComputable_looped {α β γ ε : Type}
    (G : Peg α β γ ε) (n : Nat) :
    (coreStepComputable G)^[n] .looped = .looped := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [Function.iterate_succ_apply]
      simp only [coreStepComputable]
      exact ih

private theorem runCoreFuel_eq_of_iterate {α β γ ε : Type} (G : Peg α β γ ε)
    (res : PegResult (List (α × Locs)) γ ε) (n : Nat) :
    ∀ s : HolEvalCase α β γ ε,
      (coreStepComputable G)^[n] s = .result res →
      runCoreFuel G (n + 1) s = .result res := by
  induction n with
  | zero =>
      intro s h
      simp only [Function.iterate_zero, id_eq] at h
      cases h
      rfl
  | succ n ih =>
      intro s h
      rw [Function.iterate_succ_apply] at h
      cases s with
      | result r =>
          simp only [coreStepComputable] at h
          rw [iterate_coreStepComputable_result] at h
          cases h
          simp [runCoreFuel]
      | looped =>
          simp only [coreStepComputable] at h
          rw [iterate_coreStepComputable_looped] at h
          cases h
      | ev e i r eo errs k fk =>
          simp only [runCoreFuel]
          exact ih _ h
      | ap k i r eo errs =>
          simp only [runCoreFuel]
          exact ih _ h

private theorem runCoreFuel_mono {α β γ ε : Type} (G : Peg α β γ ε)
    (res : PegResult (List (α × Locs)) γ ε) :
    ∀ (m m' : Nat) (s : HolEvalCase α β γ ε),
      runCoreFuel G m s = .result res → m ≤ m' →
        runCoreFuel G m' s = .result res := by
  intro m
  induction m with
  | zero =>
      intro m' s h _
      simp [runCoreFuel] at h
  | succ n ih =>
      intro m' s h hle
      cases m' with
      | zero => omega
      | succ m' =>
          have hle' : n ≤ m' := by omega
          cases s with
          | result r =>
              have hr : r = res := by
                simpa [runCoreFuel] using h
              subst hr
              simp [runCoreFuel]
          | looped =>
              simp [runCoreFuel] at h
          | ev e i r eo errs k fk =>
              simp only [runCoreFuel] at h ⊢
              exact ih m' _ h hle'
          | ap k i r eo errs =>
              simp only [runCoreFuel] at h ⊢
              exact ih m' _ h hle'

private theorem coreloop_of_runCoreFuel {α β γ ε : Type} (G : Peg α β γ ε)
    (res : PegResult (List (α × Locs)) γ ε) :
    ∀ (fuel : Nat) (s : HolEvalCase α β γ ε),
      0 < fuel → runCoreFuel G fuel s = .result res →
        coreloop G s = some (.result res) := by
  intro fuel
  induction fuel with
  | zero =>
      intro s hpos _
      omega
  | succ n ih =>
      intro s _ h
      cases s with
      | result r =>
          have hr : r = res := by
            simpa [runCoreFuel] using h
          subst hr
          exact coreloop_result G r
      | looped =>
          simp [runCoreFuel] at h
      | ev e i r eo errs k fk =>
          have hstep : runCoreFuel G n
              (coreStepComputable G (.ev e i r eo errs k fk)) = .result res := by
            simpa [runCoreFuel] using h
          have hn : n ≠ 0 := by
            intro h0
            subst h0
            simp [runCoreFuel] at hstep
          have hcore := ih _ (Nat.pos_of_ne_zero hn) hstep
          rw [coreStepComputable_eq G] at hcore
          rwa [coreloop_ev_step]
      | ap k i r eo errs =>
          have hstep : runCoreFuel G n
              (coreStepComputable G (.ap k i r eo errs)) = .result res := by
            simpa [runCoreFuel] using h
          have hn : n ≠ 0 := by
            intro h0
            subst h0
            simp [runCoreFuel] at hstep
          have hcore := ih _ (Nat.pos_of_ne_zero hn) hstep
          rw [coreStepComputable_eq G] at hcore
          rwa [coreloop_ap_step]

private theorem runCoreFuel_of_coreloop {α β γ ε : Type} (G : Peg α β γ ε)
    (s : HolEvalCase α β γ ε) (res : PegResult (List (α × Locs)) γ ε)
    (h : coreloop G s = some (.result res)) :
    ∃ n, runCoreFuel G (n + 1) s = .result res := by
  unfold coreloop at h
  unfold holOWHILE at h
  dsimp only at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨n, _, hres⟩ := h
  refine ⟨n, ?_⟩
  apply runCoreFuel_eq_of_iterate G res n s
  simpa [coreStepComputable_eq G] using hres

/-- Machine state for the top-level declaration-list parse. -/
def topState (s : List (Token × Locs)) :
    HolEvalCase Token PancakeNT
      (List (ParseTree Token PancakeNT Locs)) (List HolChar) :=
  .ev (mknt TopDecListNT) s [] none [] .done .failed

/-- Fuel-bounded executable PEG parse of the top-level declaration list. -/
def parseFuel (fuel : Nat) (s : List (Token × Locs)) :
    Sum (ParseTree Token PancakeNT Locs) (List (MlString × Locs)) :=
  match runCoreFuel pancakePeg fuel (topState s) with
  | .result (.success [] [e] _) => .inl e
  | .result (.success _ _ _) =>
      .inr [(ofString "Parser could not consume all tokens", unknownLoc)]
  | .result (.failure loc msg) => .inr [(MlString.implode msg, loc)]
  | .looped => .inr [(ofString "PEG execution looped during parsing", unknownLoc)]
  | _ => .inr [(ofString "Unknown error during parsing", unknownLoc)]

/-- Computable test whether a power-of-two fuel reaches a parse result. -/
def parseFuelOk (s : List (Token × Locs)) (k : Nat) : Bool :=
  match runCoreFuel pancakePeg (2 ^ k) (topState s) with
  | .result _ => true
  | _ => false

/-- Flapjack arithmetic helper: every natural is at most two to its own power. -/
theorem le_two_pow (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
      omega

/-- Every token list has some power-of-two fuel that reaches a parse result. -/
theorem exists_parseFuelOk (s : List (Token × Locs)) :
    ∃ k, parseFuelOk s k = true := by
  obtain ⟨res, hcore⟩ := coreloopTotal pancakePeg s PEG_wellformed
  have hcore' : coreloop pancakePeg (topState s) = some (.result res) := by
    simpa [topState, pancakePeg] using hcore
  obtain ⟨n, hrun⟩ := runCoreFuel_of_coreloop pancakePeg (topState s) res hcore'
  refine ⟨n + 1, ?_⟩
  have hbound : n + 1 ≤ 2 ^ (n + 1) := le_two_pow (n + 1)
  have hmono := runCoreFuel_mono pancakePeg res (n + 1) (2 ^ (n + 1))
    (topState s) hrun hbound
  simp [parseFuelOk, hmono]

/-- Least power-of-two exponent whose fuel reaches a parse result. -/
def parseFuelIndex (s : List (Token × Locs)) : Nat :=
  Nat.find (p := fun k => parseFuelOk s k = true) (exists_parseFuelOk s)

/-- Executable PEG parse of the top-level declaration list using the least
power-of-two fuel that reaches a result. -/
def parseComputable (s : List (Token × Locs)) :
    Sum (ParseTree Token PancakeNT Locs) (List (MlString × Locs)) :=
  parseFuel (2 ^ parseFuelIndex s) s

/-- Flapjack infrastructure: the computable top-level parser agrees with the
tagged `parse` definition on every token list. -/
theorem parseComputable_eq_parse (s : List (Token × Locs)) :
    parseComputable s = parse s := by
  let k := parseFuelIndex s
  have hspec : parseFuelOk s k = true :=
    Nat.find_spec (p := fun k => parseFuelOk s k = true) (exists_parseFuelOk s)
  have hres : ∃ res, runCoreFuel pancakePeg (2 ^ k) (topState s) = .result res := by
    unfold parseFuelOk at hspec
    cases hrun : runCoreFuel pancakePeg (2 ^ k) (topState s) with
    | result res => exact ⟨res, rfl⟩
    | ev e i r eo errs kk fk => simp [hrun] at hspec
    | ap kk i r eo errs => simp [hrun] at hspec
    | looped => simp [hrun] at hspec
  obtain ⟨res, hres⟩ := hres
  have hcore := coreloop_of_runCoreFuel pancakePeg res (2 ^ k) (topState s)
    (Nat.two_pow_pos k) hres
  have hpeg : pegExec pancakePeg (mknt TopDecListNT) s [] none [] .done .failed =
      .result res := by
    unfold pegExec
    have hstate : topState s =
        HolEvalCase.ev (mknt TopDecListNT) s [] none [] .done .failed := rfl
    rw [← hstate]
    rw [hcore]
  have hparseComp : parseComputable s = parseFuel (2 ^ k) s := rfl
  rw [hparseComp]
  unfold parseFuel parse
  rw [hres, hpeg]
  rfl

end Flapjack.Pancake.Parser
