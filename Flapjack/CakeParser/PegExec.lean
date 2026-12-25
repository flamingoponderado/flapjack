module

public import Flapjack.Misc.HolWhile
public import Flapjack.Misc.Location
public import Flapjack.Misc.Peg
public import Flapjack.Misc.PegGrammar

@[expose] public section

/-!
# The CakeML PEG machine (`pegexecScript.sml`)

HOL's `pegexec` theory defines the continuation datatype `kont`, the machine
state `evalcase`, the loop `coreloop` (an `OWHILE`), and the drivers `peg_exec`
and `applykont`, together with the theorems that relate the machine to the
`peg_eval` relation.  This module ports those definitions and theorems.  The
first-order machine of `pegexec_cml_foScript.sml` already owns the names `Kont`
and `EvalCase`, so the generic datatypes here are `HolKont` and `HolEvalCase`.

Renderings: HOL's `OWHILE` is the reviewed `holOWHILE`; the step function of the
loop is the named `coreStep` (HOL writes the same case expression inline in
`coreloop_def`); `OME` is `optmax maxErr` and `EOF` is `eof`, as in `pegScript`;
`n ∈ FDOM G.rules` with `G.rules ' n` is `G.rules.lookup n`; `EV`/`AP`/`Result`/
`Looped` are `.ev`/`.ap`/`.result`/`.looped`; and HOL's `bool` predicates are
`= true`/`= false`.
-/

namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg

attribute [local instance] Classical.propDecidable

/-- Original `kont` (`pegexecScript.sml:7-31`): the machine's continuations. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "kont"]
inductive HolKont (α β γ ε : Type) : Type where
  | ksym (e : PegSym α β γ ε) (k fk : HolKont α β γ ε)
  | appf1 (f : γ → γ) (k : HolKont α β γ ε)
  | appf2 (f : γ → γ → γ) (k : HolKont α β γ ε)
  | dropErr (k : HolKont α β γ ε)
  | addErr (l : Locs) (e : ε) (k : HolKont α β γ ε)
  | cmpErrs (k : HolKont α β γ ε)
  | cmpEO (eo : Option (Locs × ε)) (k : HolKont α β γ ε)
  | returnTo (i : List (α × Locs)) (r : List (Option γ)) (k : HolKont α β γ ε)
  | restoreEO (eo : Option (Locs × ε)) (k : HolKont α β γ ε)
  | poplist (f : List γ → γ) (k : HolKont α β γ ε)
  | listsym (e : PegSym α β γ ε) (f : List γ → γ) (k : HolKont α β γ ε)
  | done
  | failed

/-- Original `evalcase` (`pegexecScript.sml:46-56`): the machine's state. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "evalcase"]
inductive HolEvalCase (α β γ ε : Type) : Type where
  | ev (e : PegSym α β γ ε) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)) (errs : List (Locs × ε)) (k fk : HolKont α β γ ε)
  | ap (k : HolKont α β γ ε) (i : List (α × Locs)) (r : List (Option γ))
      (eo : Option (Locs × ε)) (errs : List (Locs × ε))
  | result (r : PegResult (List (α × Locs)) γ ε)
  | looped

/-- Original `poplist_aux_def` (`pegexecScript.sml:34`): pop the leading
    `SOME`s off the value stack.  The Lean name carries the `hol` prefix because
    the first-order machine module already declares `poplistAux`. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "poplist_aux_def"]
def holPoplistAux {γ : Type} : List γ → List (Option γ) → List γ × List (Option γ)
  | acc, some h :: t => holPoplistAux (h :: acc) t
  | acc, none :: t => (acc, t)
  | acc, [] => (acc, [])

/-- Original `poplistval_def` (`pegexecScript.sml:40`): pop the repetition's
    values and push their folded value. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "poplistval_def"]
def holPoplistval {γ : Type} (f : List γ → γ) (l : List (Option γ)) :
    List (Option γ) :=
  let p := holPoplistAux [] l
  some (f p.1) :: p.2

/-- Flapjack helper: the step function of `coreloop`.  HOL writes the same case
    expression inline in `coreloop_def`. -/
noncomputable def coreStep {α β γ ε : Type} (G : Peg α β γ ε) :
    HolEvalCase α β γ ε → HolEvalCase α β γ ε
  | .ev (.empty v) i r eo errs k _ => .ap k i (some v :: r) eo errs
  | .ev (.any tf) i r eo errs k fk =>
    match i with
    | [] =>
      let err := (eof, G.anyEof)
      .ap fk i r (optmax maxErr eo (some err)) (err :: errs)
    | h :: t => .ap k t (some (tf h) :: r) eo errs
  | .ev (.tok P tf2) i r eo errs k fk =>
    match i with
    | [] =>
      let err := (eof, G.tokEof)
      .ap fk i r (optmax maxErr eo (some err)) (err :: errs)
    | h :: t =>
      if P h.1 = true then .ap k t (some (tf2 h) :: r) eo errs
      else
        let err := (sloc i, G.tokFalse)
        .ap fk i r (optmax maxErr eo (some err)) (err :: errs)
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
    .ap fk i r (optmax maxErr eo (some err')) (err' :: errs)
  | .ap .done _ [] _ _ => .looped
  | .ap .done _ (none :: _) _ _ => .looped
  | .ap .done i (some rv :: _) eo _ => .result (.success i rv eo)
  | .ap .failed _ _ _ [] => .looped
  | .ap .failed _ _ _ ((l, e) :: _) => .result (.failure l e)
  | .ap (.dropErr _) _ _ _ [] => .looped
  | .ap (.dropErr k) i r eo (_ :: t) => .ap k i r eo t
  | .ap (.addErr l e k) i r eo errs =>
    .ap k i r (optmax maxErr eo (some (l, e))) ((l, e) :: errs)
  | .ap (.cmpErrs _) _ _ _ [] => .looped
  | .ap (.cmpErrs _) _ _ _ [_] => .looped
  | .ap (.cmpErrs k) i r eo ((l2, er2) :: (l1, er1) :: rest) =>
    .ap k i r eo
      ((if locsLe l1 l2 then (l2, er2) else (l1, er1)) :: rest)
  | .ap (.cmpEO _ _) _ _ _ [] => .looped
  | .ap (.cmpEO eo1 k) i r _ ((l, err) :: rest) =>
    .ap k i r (optmax maxErr eo1 (some (l, err))) ((l, err) :: rest)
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

/-- Original `coreloop_def` (`pegexecScript.sml:59-152`): run the machine until
    it reaches a `Result` or gets stuck. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "coreloop_def"]
noncomputable def coreloop {α β γ ε : Type} (G : Peg α β γ ε) :
    HolEvalCase α β γ ε → Option (HolEvalCase α β γ ε) :=
  holOWHILE (fun s => match s with | .result _ => false | _ => true) (coreStep G)

/-- Original `peg_exec_def` (`pegexecScript.sml:154`): start the machine on a
    PEG expression. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "peg_exec_def"]
noncomputable def pegExec {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε)
    (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
    (errs : List (Locs × ε)) (k fk : HolKont α β γ ε) : HolEvalCase α β γ ε :=
  match coreloop G (.ev e i r eo errs k fk) with
  | some res => res
  | none => .looped

/-- Original `applykont_def` (`pegexecScript.sml:161`): resume the machine from
    a continuation. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "applykont_def"]
noncomputable def applykont {α β γ ε : Type} (G : Peg α β γ ε) (k : HolKont α β γ ε)
    (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
    (errs : List (Locs × ε)) : HolEvalCase α β γ ε :=
  match coreloop G (.ap k i r eo errs) with
  | some res => res
  | none => .looped

/-- Original `coreloop_result` (`pegexecScript.sml:167`): a finished state is
    returned at once. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "coreloop_result"]
theorem coreloop_result {α β γ ε : Type} (G : Peg α β γ ε)
    (x : PegResult (List (α × Locs)) γ ε) :
    coreloop G (.result x) = some (.result x) := by
  rw [coreloop, holOWHILE_thm]
  simp

/-- Flapjack helper: the loop's step function leaves `Looped` fixed. -/
theorem coreStep_looped {α β γ ε : Type} (G : Peg α β γ ε) :
    coreStep G .looped = .looped := rfl

/-- Original `coreloop_Looped` (`pegexecScript.sml:173`): a stuck state loops
    forever. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "coreloop_Looped"]
theorem coreloop_Looped {α β γ ε : Type} (G : Peg α β γ ε) :
    coreloop G .looped = none := by
  rw [coreloop, holOWHILE_eq_none]
  intro n
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, coreStep_looped]
    exact ih

/-- Flapjack helper: HOL's local `OME_NONE` (`pegexecScript.sml:260`), where
    `OME` is the overloaded `optmax MAXerr`. -/
theorem optmaxMaxErr_none {ε : Type} (eo : Option (Locs × ε)) :
    optmax maxErr none eo = eo ∧ optmax maxErr eo none = eo := by
  cases eo with
  | none => exact ⟨rfl, rfl⟩
  | some x => exact ⟨rfl, rfl⟩

/-- Original `MAXerr_id` (`pegexecScript.sml:278`): a span is its own maximum. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "MAXerr_id"]
theorem maxErr_id {ε : Type} (x : Locs × ε) : maxErr x x = x := by
  unfold maxErr
  split
  · rfl
  · rfl

/-- Flapjack helper: the loop takes one step from an `EV` state. -/
theorem coreloop_ev_step {α β γ ε : Type} (G : Peg α β γ ε) (e : PegSym α β γ ε)
    (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
    (errs : List (Locs × ε)) (k fk : HolKont α β γ ε) :
    coreloop G (.ev e i r eo errs k fk) =
      coreloop G (coreStep G (.ev e i r eo errs k fk)) := by
  rw [coreloop, holOWHILE_thm]
  rfl

/-- Flapjack helper: the loop takes one step from an `AP` state. -/
theorem coreloop_ap_step {α β γ ε : Type} (G : Peg α β γ ε) (k : HolKont α β γ ε)
    (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
    (errs : List (Locs × ε)) :
    coreloop G (.ap k i r eo errs) = coreloop G (coreStep G (.ap k i r eo errs)) := by
  rw [coreloop, holOWHILE_thm]
  rfl

/-- Original `peg_exec_thm` (`pegexecScript.sml:249`, HOL's `LIST_CONJ
    better_peg_execs`): one equation per `peg_eval` constructor, relating
    `peg_exec` to `applykont`. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "peg_exec_thm" 253]
theorem pegExec_thm {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε))
    (k fk : HolKont α β γ ε) :
    (∀ v, pegExec G (.empty v) i r eo errs k fk =
        applykont G k i (some v :: r) eo errs) ∧
    (∀ P f, pegExec G (.tok P f) [] r eo errs k fk =
        applykont G fk [] r (optmax maxErr eo (some (eof, G.tokEof)))
          ((eof, G.tokEof) :: errs)) ∧
    (∀ P f x xs, pegExec G (.tok P f) (x :: xs) r eo errs k fk =
        if P x.1 = true then applykont G k xs (some (f x) :: r) eo errs
        else applykont G fk (x :: xs) r
          (optmax maxErr eo (some (sloc (x :: xs), G.tokFalse)))
          ((sloc (x :: xs), G.tokFalse) :: errs)) ∧
    (∀ f, pegExec G (.any f) [] r eo errs k fk =
        applykont G fk [] r (optmax maxErr eo (some (eof, G.anyEof)))
          ((eof, G.anyEof) :: errs)) ∧
    (∀ f x xs, pegExec G (.any f) (x :: xs) r eo errs k fk =
        applykont G k xs (some (f x) :: r) eo errs) ∧
    (∀ e1 e2 sf, pegExec G (.seq e1 e2 sf) i r eo errs k fk =
        pegExec G e1 i r eo errs
          (.restoreEO eo (.ksym e2 (.appf2 sf k) (.cmpEO eo (.returnTo i r fk)))) fk) ∧
    (∀ e1 e2 cf, pegExec G (.choice e1 e2 cf) i r eo errs k fk =
        pegExec G e1 i r eo errs (.appf1 (fun x => cf (.inl x)) k)
          (.returnTo i r
            (.ksym e2 (.dropErr (.appf1 (fun x => cf (.inr x)) k)) (.cmpErrs fk)))) ∧
    (∀ e v, pegExec G (.not e v) i r eo errs k fk =
        pegExec G e i r eo errs
          (.restoreEO eo (.returnTo i r (.addErr (sloc i) G.notFail fk)))
          (.restoreEO eo (.returnTo i (some v :: r) (.dropErr k)))) ∧
    (∀ e lf, pegExec G (.rpt e lf) i r eo errs k fk =
        pegExec G e i (none :: r) eo errs
          (.restoreEO eo (.listsym e lf k)) (.poplist lf k)) ∧
    (∀ err, pegExec G (.error err) i r eo errs k fk =
        applykont G fk i r (optmax maxErr eo (some (sloc i, err)))
          ((sloc i, err) :: errs)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    rw [pegExec, applykont, coreloop_ev_step]
    rfl
  · intro P f
    rw [pegExec, applykont, coreloop_ev_step]
    rfl
  · intro P f x xs
    rw [pegExec, coreloop_ev_step]
    simp only [coreStep]
    by_cases h : P x.1 = true
    · simp [h, applykont]
    · simp [h, applykont]
  · intro f
    rw [pegExec, applykont, coreloop_ev_step]
    rfl
  · intro f x xs
    rw [pegExec, applykont, coreloop_ev_step]
    rfl
  · intro e1 e2 sf
    rw [pegExec, coreloop_ev_step]
    rfl
  · intro e1 e2 cf
    rw [pegExec, coreloop_ev_step]
    rfl
  · intro e v
    rw [pegExec, coreloop_ev_step]
    rfl
  · intro e lf
    rw [pegExec, coreloop_ev_step]
    rfl
  · intro err
    rw [pegExec, applykont, coreloop_ev_step]
    rfl

/-- Original `applykont_thm` (`pegexecScript.sml:253`, HOL's `LIST_CONJ
    better_apply`): one equation per continuation constructor. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "applykont_thm"]
theorem applykont_thm {α β γ ε : Type} (G : Peg α β γ ε) (i : List (α × Locs))
    (r : List (Option γ)) (eo : Option (Locs × ε)) (errs : List (Locs × ε)) :
    (∀ e k fk, applykont G (.ksym e k fk) i r eo errs =
        pegExec G e i r eo errs k fk) ∧
    (∀ f k v, applykont G (.appf1 f k) i (some v :: r) eo errs =
        applykont G k i (some (f v) :: r) eo errs) ∧
    (∀ f k v1 v2, applykont G (.appf2 f k) i (some v1 :: some v2 :: r) eo errs =
        applykont G k i (some (f v2 v1) :: r) eo errs) ∧
    (∀ i' r' k, applykont G (.returnTo i' r' k) i r eo errs =
        applykont G k i' r' eo errs) ∧
    (∀ l e k, applykont G (.addErr l e k) i r eo errs =
        applykont G k i r (optmax maxErr eo (some (l, e))) ((l, e) :: errs)) ∧
    (∀ k, applykont G (.dropErr k) i r eo ([] : List (Locs × ε)) = .looped) ∧
    (∀ k e errs', applykont G (.dropErr k) i r eo (e :: errs') =
        applykont G k i r eo errs') ∧
    (∀ k l1 er1 l2 er2 errs',
      applykont G (.cmpErrs k) i r eo ((l1, er1) :: (l2, er2) :: errs') =
        applykont G k i r eo
          ((if locsLe l2 l1 then (l1, er1) else (l2, er2)) :: errs')) ∧
    (applykont G .done i ([] : List (Option γ)) eo errs = .looped) ∧
    (∀ rs, applykont G .done i (none :: rs) eo errs = .looped) ∧
    (∀ rv rs, applykont G .done i (some rv :: rs) eo errs =
        .result (.success i rv eo)) ∧
    (applykont G .failed i r eo ([] : List (Locs × ε)) = .looped) ∧
    (∀ l e errs', applykont G .failed i r eo ((l, e) :: errs') =
        .result (.failure l e)) ∧
    (∀ f k, applykont G (.poplist f k) i r eo ([] : List (Locs × ε)) = .looped) ∧
    (∀ f k le errs', applykont G (.poplist f k) i r eo (le :: errs') =
        applykont G k i (holPoplistval f r) eo errs') ∧
    (∀ e f k, applykont G (.listsym e f k) i r eo errs =
        pegExec G e i r eo errs (.restoreEO eo (.listsym e f k)) (.poplist f k)) ∧
    (∀ eo0 k, applykont G (.restoreEO eo0 k) i r eo errs =
        applykont G k i r eo0 errs) ∧
    (∀ eo0 k l err errs', applykont G (.cmpEO eo0 k) i r eo ((l, err) :: errs') =
        applykont G k i r (optmax maxErr eo0 (some (l, err))) ((l, err) :: errs')) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e k fk
    rw [applykont, pegExec, coreloop_ap_step]
    rfl
  · intro f k v
    rw [applykont, coreloop_ap_step]
    rfl
  · intro f k v1 v2
    rw [applykont, coreloop_ap_step]
    rfl
  · intro i' r' k
    rw [applykont, coreloop_ap_step]
    rfl
  · intro l e k
    rw [applykont, coreloop_ap_step]
    rfl
  · intro k
    rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_Looped]
  · intro k e errs'
    rw [applykont, coreloop_ap_step]
    rfl
  · intro k l1 er1 l2 er2 errs'
    rw [applykont, coreloop_ap_step]
    rfl
  · rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_Looped]
  · intro rs
    rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_Looped]
  · intro rv rs
    rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_result]
  · rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_Looped]
  · intro l e errs'
    rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_result]
  · intro f k
    rw [applykont, coreloop_ap_step]
    simp only [coreStep]
    rw [coreloop_Looped]
  · intro f k le errs'
    rw [applykont, coreloop_ap_step]
    rfl
  · intro e f k
    rw [applykont, pegExec, coreloop_ap_step]
    rfl
  · intro eo0 k
    rw [applykont, coreloop_ap_step]
    rfl
  · intro eo0 k l err errs'
    rw [applykont, coreloop_ap_step]
    rfl

/-- Original `peg_nt_thm` (`pegexecScript.sml:249`): a nonterminal expands to
    its rule when the rule is defined.  HOL's `n ∈ FDOM G.rules` guard with
    `G.rules ' n` is the reviewed lookup match. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "peg_nt_thm"]
theorem pegNtThm {α β γ ε : Type} (G : Peg α β γ ε) (n : Sum β Nat) (nfn : γ → γ)
    (i : List (α × Locs)) (r : List (Option γ)) (eo : Option (Locs × ε))
    (errs : List (Locs × ε)) (k fk : HolKont α β γ ε) :
    pegExec G (.nt n nfn) i r eo errs k fk =
      match G.rules.lookup n with
      | some rule => pegExec G rule i r eo errs (.appf1 nfn k) fk
      | none => .looped := by
  rw [pegExec, coreloop_ev_step]
  simp only [coreStep]
  cases h : G.rules.lookup n with
  | some rule => rfl
  | none => rw [coreloop_Looped]

/-- Flapjack helper: `maxErr` picks the pair with the larger start position. -/
theorem maxErr_eq_left {ε : Type} (a b : Locs × ε) (h : locsLe a.1 b.1) :
    maxErr a b = b := by
  unfold maxErr
  rw [ite_eq_left h]

/-- Flapjack helper: `maxErr` keeps the left pair when its start is larger. -/
theorem maxErr_eq_right {ε : Type} (a b : Locs × ε) (h : ¬ locsLe a.1 b.1) :
    maxErr a b = a := by
  unfold maxErr
  rw [ite_eq_right h]

/-- Flapjack helper: `maxErr` is associative, because `locsLe` is a total
    preorder (`locsLe_total`, `locsLe_trans`).  HOL derives the same fact inside
    its `OME_ASSOC` proof. -/
theorem maxErr_assoc {ε : Type} (a b c : Locs × ε) :
    maxErr (maxErr a b) c = maxErr a (maxErr b c) := by
  by_cases hab : locsLe a.1 b.1
  · rw [maxErr_eq_left a b hab]
    by_cases hbc : locsLe b.1 c.1
    · have hac : locsLe a.1 c.1 := locsLe_trans a.1 b.1 c.1 ⟨hab, hbc⟩
      rw [maxErr_eq_left b c hbc, maxErr_eq_left a c hac]
    · rw [maxErr_eq_right b c hbc, maxErr_eq_left a b hab]
  · rw [maxErr_eq_right a b hab]
    have hba : locsLe b.1 a.1 := (locsLe_total a.1 b.1).resolve_left hab
    by_cases hbc : locsLe b.1 c.1
    · rw [maxErr_eq_left b c hbc]
    · have hac : ¬ locsLe a.1 c.1 :=
        fun h => hbc (locsLe_trans b.1 a.1 c.1 ⟨hba, h⟩)
      rw [maxErr_eq_right b c hbc, maxErr_eq_right a c hac, maxErr_eq_right a b hab]

/-- Flapjack helper: `optmax` with `none` on the left is the identity. -/
theorem optmax_none_left {β : Type} (f : β → β → β) (x : Option β) :
    optmax f none x = x := by
  cases x with
  | none => rfl
  | some y => rfl

/-- Flapjack helper: `optmax` with `none` on the right is the identity. -/
theorem optmax_none_right {β : Type} (f : β → β → β) (x : Option β) :
    optmax f x none = x := by
  cases x with
  | none => rfl
  | some y => rfl

/-- Flapjack helper: HOL's local `OME_ASSOC` (`pegexecScript.sml:265`), where
    `OME` is the overloaded `optmax MAXerr`. -/
theorem optmaxMaxErr_assoc {ε : Type} (eo1 eo2 eo3 : Option (Locs × ε)) :
    optmax maxErr eo1 (optmax maxErr eo2 eo3) =
      optmax maxErr (optmax maxErr eo1 eo2) eo3 := by
  cases eo1 with
  | none => rw [optmax_none_left, optmax_none_left]
  | some a =>
    cases eo2 with
    | none => rw [optmax_none_left, optmax_none_right]
    | some b =>
      cases eo3 with
      | none => rw [optmax_none_right, optmax_none_right]
      | some c => simp only [optmax, maxErr_assoc]

/-- Flapjack infrastructure: a PEG result is inhabited as soon as its error
    type is, because HOL types are always inhabited. -/
instance instNonemptyPegResult {α γ ε : Type} [Nonempty ε] : Nonempty (PegResult α γ ε) :=
  ⟨.failure eof (Classical.choice ‹Nonempty ε›)⟩

/-- Original `destResult_def` (`pegexecScript.sml:389`): project the result out
    of a finished machine state.  HOL's `TotalDefn` fills the other constructors
    with `ARB`, rendered by `holArb` at the same `pegresult` type. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "destResult_def"
  (total_function_inhabitants := [ε])]
noncomputable def destResult {α β γ ε : Type} [Nonempty ε] :
    HolEvalCase α β γ ε → PegResult (List (α × Locs)) γ ε
  | .result r => r
  | _ => holArb (PegResult (List (α × Locs)) γ ε)

/-- Original `pegparse_def` (`pegexecScript.sml:392`): the parser driver, which
    runs the machine and keeps only a successful result. -/
@[hol "HOL/examples/formal-languages/context-free/pegexecScript.sml" "pegparse_def"
  (total_function_inhabitants := [γ, ε])]
noncomputable def pegparse {α β γ ε : Type} [Nonempty γ] [Nonempty ε]
    (G : Peg α β γ ε) (s : List (α × Locs)) :
    Option (List (α × Locs) × γ × Option (Locs × ε)) :=
  if wfG G then
    match destResult (pegExec G G.start s [] none [] .done .failed) with
    | .success s' v eo => some (s', v, eo)
    | .failure _ _ => none
  else none

end Flapjack.CakeParser
