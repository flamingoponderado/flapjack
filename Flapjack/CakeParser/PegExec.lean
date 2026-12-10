module

public import Flapjack.Misc.HolWhile
public import Flapjack.Misc.Location
public import Flapjack.Misc.Peg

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

end Flapjack.CakeParser
