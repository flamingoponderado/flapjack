module

public meta import Lean

/-!
# Case tactics: `close_cases` and `case_eqs`

Flapjack proof infrastructure with no HOL declaration. This module is separate
from `Flapjack/Misc/ProofTactics.lean` so that a change here rebuilds only the
proofs that import it. A proof module that uses these tactics adds
`import Flapjack.Misc.ProofTactics.Cases`. The import is private (not
`public import`), so that a proof-only edit rebuilds only that module.

HOL closes most cases of an evaluator induction with one automatic tactic
(`recInduct evaluate_ind >> rw [Once evaluate_def] >> gvs [AllCaseEqs ()]`) and
spells out only the interesting ones. The tactics below give Lean proofs the
same shape.

* `close_cases => tac` runs one closer on every open goal and reports, by
  case name, the goals it could not close. `close_cases leaving c₁ c₂ => tac`
  keeps the named cases for the proof text that follows, and
  `close_cases? => tac` suggests that list.
* `case_eqs at h` is `gvs [AllCaseEqs ()]` for one hypothesis: it splits every
  `match` and `if` in `h`, discards the impossible branches, and substitutes
  the variable equations that remain.

`unfoldSplit f` in `Flapjack/Misc/ProofTactics.lean` is the older, unhygienic
form of `case_eqs` for a hypothesis named `run`.

Tests are in `Flapjack/Test/ProofTactics.lean`.
-/

namespace Flapjack.ProofTactics

/-- `some a >>= f` computes to `f a`. `case_eqs` uses this as a definitional
rewrite rule; core Lean states it only for `Option.bind`. -/
public theorem some_bind {α β : Type u} (a : α) (f : α → Option β) : (some a >>= f) = f a :=
  rfl

/-- `none >>= f` computes to `none`. See `some_bind`. -/
public theorem none_bind {α β : Type u} (f : α → Option β) : (none >>= f) = none :=
  rfl

end Flapjack.ProofTactics

public meta section

namespace Flapjack.ProofTactics

open Lean Meta Elab Tactic

/-- The name shown for a goal in `close_cases` messages. -/
private def caseLabel (goal : MVarId) (index : Nat) : MetaM MessageData := do
  let tag ← goal.getTag
  if tag.isAnonymous then
    return m!"goal {index + 1} (it has no case name)"
  else
    return m!"case `{tag.eraseMacroScopes}`"

/-- Whether the user-written case name `name` selects a goal tagged `tag`.
As for the `case` tactic, a suffix of the tag is enough. -/
private def selectsCase (name tag : Name) : Bool :=
  let tag := tag.eraseMacroScopes
  !tag.isAnonymous && (name == tag || name.isSuffixOf tag)

/-- Run `closer` on `goal` alone. Returns `none` when the goal is closed.
Otherwise the proof state is restored and the reason is returned. -/
private def tryClose (closer : Syntax) (goal : MVarId) (label : MessageData) :
    TacticM (Option MessageData) := do
  let saved ← saveState
  let attempt : TacticM (Option MessageData) := do
    setGoals [goal]
    withoutRecover (evalTactic closer)
    let remaining ← getUnsolvedGoals
    if remaining.isEmpty then
      return none
    else
      let shown ← remaining.mapM fun unsolved => do
        return m!"{← Meta.ppGoal unsolved}"
      return some m!"the closer left{indentD (MessageData.joinSep shown m!"\n\n")}"
  let attempt : TacticM (Option MessageData) := do
    -- A closer can log an error and still close the goal (a nested `by` recovers
    -- from its own error). Such a goal counts as not closed.
    let earlier := (← getThe Core.State).messages
    modifyThe Core.State fun state => { state with messages := {} }
    let outcome ← try attempt finally
      modifyThe Core.State fun state => { state with messages := earlier ++ state.messages }
    let logged := (← getThe Core.State).messages.toList.drop earlier.toList.length
    let errors := logged.filter (·.severity == .error)
    if outcome.isNone && !errors.isEmpty then
      let texts ← errors.mapM fun message => return m!"{← message.data.format}"
      return some m!"the closer logged an error:{indentD (MessageData.joinSep texts m!"\n")}"
    return outcome
  try
    let outcome ← tryCatchRuntimeEx attempt fun failure => do
      if failure.isRuntime then
        -- Keep the exception a runtime exception (same tag), so that `first`
        -- and `try` around `close_cases` do not catch it either.
        saved.restore
        let kind := failure.toMessageData.stripNestedTags.kind
        throw <| Exception.error failure.getRef <| MessageData.tagged kind
          m!"close_cases: the closer ran out of resources on {label}.\n\
            Name that case after `leaving` and prove it separately.\n{failure.toMessageData}"
      else
        -- Render now: the metavariables of the attempt do not survive `restore`.
        let naming : NamingContext :=
          { currNamespace := ← getCurrNamespace, openDecls := ← getOpenDecls }
        let message ← addMessageContext failure.toMessageData
        return some m!"{← (MessageData.withNamingContext naming message).format}"
    if outcome.isSome then
      saved.restore
    return outcome
  catch failure =>
    saved.restore
    throw failure

/-- The shared implementation of `close_cases`.

* `kept`: case names the closer must not touch (`leaving`).
* `strict`: fail when a goal outside `kept` stays open.

Returns the tags of the goals that stayed open although the closer ran. -/
private def closeCasesCore (closer : Syntax) (kept : Array Syntax) (strict : Bool) :
    TacticM (Array Name) := do
  let goals ← getUnsolvedGoals
  let keptNames := kept.map (·.getId)
  let mut usedKept : Array Name := #[]
  let mut remaining : Array MVarId := #[]
  let mut openTags : Array Name := #[]
  let mut failures : Array MessageData := #[]
  let mut index := 0
  for goal in goals do
    let tag ← goal.getTag
    let label ← caseLabel goal index
    index := index + 1
    if (← goal.isAssigned) then
      continue
    match keptNames.find? (selectsCase · tag) with
    | some name =>
      usedKept := usedKept.push name
      remaining := remaining.push goal
    | none =>
      match ← tryClose closer goal label with
      | none => pure ()
      | some reason =>
        remaining := remaining.push goal
        openTags := openTags.push tag.eraseMacroScopes
        failures := failures.push m!"{label}:{indentD reason}"
  setGoals remaining.toList
  for name in kept do
    unless usedKept.contains name.getId do
      throwErrorAt name "close_cases: there is no open case `{name.getId}` to leave"
  if strict && !failures.isEmpty then
    throwError "close_cases: {failures.size} of {goals.length} goals stay open. \
      Name them after `leaving` or strengthen the closer.\n\n\
      {MessageData.joinSep failures.toList m!"\n\n"}"
  return openTags

/--
`close_cases => tac` runs the tactic sequence `tac` on every open goal and
requires it to close each one. It is meant to follow `induction`,
`fun_induction`, `cases` or a `refine` with named holes, where HOL would write
`recInduct ... >> gvs [...]`.

`close_cases leaving c₁ c₂ => tac` does not run `tac` on the cases `c₁` and
`c₂`; they stay open, unchanged and in their original order, for the `case`
blocks that follow. Every other goal must be closed. A name selects a goal as
in the `case` tactic: by its tag or a suffix of its tag.

On failure the error lists every case the closer could not close, each with
its own error or the goals the closer left there, and the proof state is the
one before the tactic. `tac` never changes a goal it cannot close. A goal
counts as not closed when `tac` logged an error while closing it.

If `tac` exceeds the heartbeat or recursion limit on a case, `close_cases`
stops with an error that names the case. As for any resource failure, `first`
and `try` around `close_cases` do not catch it.

```lean
theorem length_double (xs : List Nat) : (xs ++ xs).length = 2 * xs.length := by
  induction xs
  close_cases leaving cons => rfl
  case cons head tail ih =>
    simp only [List.length_append, List.length_cons]
    omega
```

Use `close_cases?` while writing a proof to find the cases to leave.
-/
syntax (name := closeCases) "close_cases" (&" leaving" (ppSpace colGt ident)+)? " => "
  tacticSeq : tactic

/--
`close_cases? => tac` runs `tac` on every open goal like `close_cases`, keeps
the goals it cannot close, and suggests the `close_cases leaving ... => tac`
call that records them. It is a writing aid: replace it with the suggestion.
-/
syntax (name := closeCasesSuggest) "close_cases?" " => " tacticSeq : tactic

elab_rules : tactic
  | `(tactic| close_cases $[leaving $kept*]? => $closer) => do
    let _ ← closeCasesCore closer (kept.getD #[]) (strict := true)

elab_rules : tactic
  | `(tactic| close_cases?%$token => $closer) => do
    let openTags ← closeCasesCore closer #[] (strict := false)
    if openTags.any (·.isAnonymous) then
      logWarningAt token "close_cases?: some goals that stay open have no case name, \
        so `leaving` cannot name them"
    let names := openTags.filter (!·.isAnonymous) |>.map fun tag => mkIdent tag
    let suggestion ←
      if names.isEmpty then
        `(tactic| close_cases => $closer)
      else
        `(tactic| close_cases leaving $names* => $closer)
    Lean.Meta.Tactic.TryThis.addSuggestion (← getRef) suggestion

/-- Whether `type` is an equation between two constructor applications. -/
private def isConstructorEquation (type : Expr) : MetaM Bool := do
  let some (_, lhs, rhs) := type.eq? | return false
  let lhs ← whnfR lhs
  let rhs ← whnfR rhs
  return (← isConstructorApp lhs) && (← isConstructorApp rhs)

/-- Whether `e` is a `Nat`, `Int`, `Fin`, `BitVec`, `Char` or `String` literal. -/
private def isLiteralValue (e : Expr) : MetaM Bool := do
  if (← getNatValue? e).isSome then return true
  if (← getIntValue? e).isSome then return true
  if (← getCharValue? e).isSome then return true
  if (getStringValue? e).isSome then return true
  if (← getBitVecValue? e).isSome then return true
  return (← getFinValue? e).isSome

/-- Whether `e` is `x + k` for a `Nat` literal `k`. -/
private def isNatOffset (e : Expr) : MetaM Bool := do
  unless e.isAppOfArity ``HAdd.hAdd 6 do return false
  unless (← getNatValue? e.appArg!).isSome do return false
  return (← whnfR (← inferType e)).isConstOf ``Nat

/-- Whether the equation `lhs = rhs` is decided or shortened by literal
arithmetic: two literals, or two `Nat` terms that are literals or offsets
`x + k`. Such an equation must not go to `injection`, which would peel one
successor at a time. -/
private def isLiteralEquation (lhs rhs : Expr) : MetaM Bool := do
  let leftLiteral ← isLiteralValue lhs
  let rightLiteral ← isLiteralValue rhs
  if leftLiteral && rightLiteral then return true
  let leftOffset ← isNatOffset lhs
  let rightOffset ← isNatOffset rhs
  if leftOffset && (rightOffset || (← getNatValue? rhs).isSome) then return true
  return rightOffset && (← getNatValue? lhs).isSome

/-- The simprocs that decide equations between literals and cancel `Nat`
offsets. -/
private def literalSimprocs : CoreM Simp.Simprocs := do
  let mut simprocs : Simp.Simprocs := {}
  for name in [``Nat.reduceEqDiff, ``Int.reduceEq, ``Fin.reduceEq, ``BitVec.reduceEq,
      ``Char.reduceEq, ``String.reduceEq] do
    simprocs ← simprocs.add name (post := true)
  return simprocs

/-- Take apart the hypotheses named in `pending` (unique internal names):
conjunctions and existentials are destructed, equations `t = t` are dropped,
equations between literals or `Nat` offsets are decided or shortened by
literal arithmetic, equations between constructor applications are replaced by
the equations of their arguments (or close the goal when the constructors
differ), `False` closes the goal, and an equation with a variable on one side
is substituted. Returns `none` when the goal was
closed, otherwise the new goal and the names of the hypotheses that remain. -/
private partial def destructHyps (goal : MVarId) (pending : List Name)
    (finished : Array Name := #[]) : MetaM (Option (MVarId × Array Name)) := do
  match pending with
  | [] => return some (goal, finished)
  | name :: rest =>
    goal.withContext do
      let some decl := (← getLCtx).findFromUserName? name
        | destructHyps goal rest finished
      let type ← whnfR (← instantiateMVars decl.type)
      if type.isFalse then
        goal.assign (← mkFalseElim (← goal.getType) decl.toExpr)
        return none
      if type.isAppOfArity ``And 2 || type.isAppOfArity ``Exists 2 then
        let leftName ← mkFreshUserName `h
        let rightName ← mkFreshUserName `h
        let subgoals ← goal.cases decl.fvarId #[{ varNames := [leftName, rightName] }]
        let some subgoal := subgoals[0]?
          | throwError "case_eqs: internal error, `cases` returned no goal"
        let fresh ← subgoal.mvarId.withContext do
          let lctx ← getLCtx
          let mut names : List Name := []
          for field in subgoal.fields do
            if let .fvar fieldId := field then
              if let some fieldDecl := lctx.find? fieldId then
                if (← isProp fieldDecl.type) then
                  names := names ++ [fieldDecl.userName]
          return names
        return ← destructHyps subgoal.mvarId (fresh ++ rest) finished
      if let some (_, lhs, rhs) := type.eq? then
        if lhs == rhs then
          -- `x = x` carries no information.
          let cleared ← observing? (goal.clear decl.fvarId)
          match cleared with
          | some newGoal => return ← destructHyps newGoal rest finished
          | none => return ← destructHyps goal rest (finished.push name)
        if (← isLiteralEquation lhs rhs) then
          let context ← Simp.mkContext (simpTheorems := #[])
            (congrTheorems := ← getSimpCongrTheorems)
          let (result, _) ← simpLocalDecl goal decl.fvarId context #[← literalSimprocs]
          match result with
          | none => return none
          | some (newId, newGoal) =>
            return ← newGoal.withContext do
              let newType ← whnfR (← instantiateMVars (← newId.getType))
              if newType.isTrue then
                let cleared ← observing? (newGoal.clear newId)
                return ← destructHyps (cleared.getD newGoal) rest finished
              if newType == type then
                -- No progress (for example a literal of a type without a simproc).
                return ← destructHyps newGoal rest (finished.push name)
              let unique ← mkFreshUserName `h
              let renamed ← newGoal.rename newId unique
              destructHyps renamed (unique :: rest) finished
        if (← isConstructorEquation type) then
          match ← injection goal decl.fvarId with
          | .solved => return none
          | .subgoal newGoal newEqs _ =>
            let mut current := newGoal
            let mut fresh : List Name := []
            for equation in newEqs do
              let unique ← mkFreshUserName `h
              current ← current.rename equation unique
              fresh := fresh ++ [unique]
            return ← destructHyps current (fresh ++ rest) finished
        let variableSide := match type.eq? with
          | some (_, lhs, rhs) => lhs.isFVar || rhs.isFVar
          | none => false
        if variableSide then
          let substituted ← observing? (subst goal decl.fvarId)
          match substituted with
          | some newGoal => return ← destructHyps newGoal rest finished
          | none => return ← destructHyps goal rest (finished.push name)
      destructHyps goal rest (finished.push name)

/-- Split every `match` and `if` in the hypothesis `h` of `goal`, reduce `h` in
each branch, and repeat on the branches where the reduction changed `h`: a
reduced continuation can show a `match` that `split` could not see before.

The reduction is `dsimp only` (beta, a `match` on a constructor, a projection
of a constructor, `let`) together with `pure` and bind of `Option` applied to
`some` or `none`. It unfolds no definition. The loop ends because `dsimp only`
fails on a reduced hypothesis; `rounds` bounds it as well. -/
private partial def splitAndReduce (h : TSyntax `ident) (goal : MVarId) (rounds : Nat := 64) :
    TacticM (Array MVarId) := do
  setGoals [goal]
  evalTactic (← `(tactic| repeat' split at $h:ident))
  let branches ← getUnsolvedGoals
  let mut results : Array MVarId := #[]
  for branch in branches do
    setGoals [branch]
    -- `dsimp` fails when it changes nothing; the `catch` restores the state.
    let reduced ←
      try
        withoutRecover <| evalTactic (← `(tactic|
          dsimp only [Option.pure_def, some_bind, none_bind, Option.bind_some,
            Option.bind_none] at $h:ident))
        pure true
      catch _ =>
        pure false
    if reduced && rounds > 0 then
      for next in ← getUnsolvedGoals do
        results := results ++ (← splitAndReduce h next (rounds - 1))
    else
      results := results.push branch
  return results

/--
`case_eqs at h` analyses the hypothesis `h` by cases, as HOL's
`gvs [AllCaseEqs ()]` does for an assumption `evaluate (p, s) = (res, t)` after
the evaluator has been unfolded. On the main goal it

1. splits every `match` and `if` in `h` (`repeat' split at h`), reduces `h`
   in each branch, and splits again while the reduction shows a new `match`
   or `if`. The reduction is `dsimp only at h` (beta, a `match` on a
   constructor, a projection of a constructor, `let`) together with `pure`
   and bind of `Option` on `some` or `none`. So after
   `simp only [f, bind, Option.bind] at h` one `case_eqs at h` follows a
   chain of binds to its end; no `dsimp only at h` is needed in between;
2. in each branch takes `h` apart: conjunctions and existentials are
   destructed, an equation between constructor applications becomes the
   equations of the arguments, and a branch where `h` is `False` or equates
   different constructors is closed;
3. decides equations between literals (`Nat`, `Int`, `Fin`, `BitVec`, `Char`,
   `String`): equal literals are dropped and unequal ones close the branch.
   `Nat` offsets are cancelled, so `n + 5000 = m + 5000` becomes `n = m`;
4. drops every equation `t = t`;
5. substitutes each resulting equation that has a variable on one side.

Only `h` and its parts are analysed, and no definition is unfolded: a bind
whose first argument is not `some` or `none` stays as it is unless it was
unfolded to a `match` beforehand. A branch stays open when it is impossible
for another reason, for example when two discriminant equations that `split`
added contradict each other (`f x = some v` and `f x = none`); close such a
branch with `simp_all` or `contradiction` after `case_eqs`.

The parts of `h` that remain are again called `h` (the last one is the
accessible one; use `rename_i` for the others), and the discriminant equations
that `split` adds are anonymous. Other goals are untouched. The tactic fails
if `h` is not a hypothesis of the main goal; it succeeds without change when
there is nothing to split or take apart.

```lean
example (f : Nat → Option Nat) (x y : Nat)
    (h : (match f x with | some v => some (v, x) | none => none) = some (y, 3)) :
    f x = some y := by
  case_eqs at h
  assumption
```

Here the `none` branch is closed, and in the `some v` branch `y` is replaced
by `v` and `x` by `3`, leaving the discriminant equation `f 3 = some v`.
-/
syntax (name := caseEqs) "case_eqs" " at " ident : tactic

elab_rules : tactic
  | `(tactic| case_eqs at $h:ident) => do
    let main ← getMainGoal
    let others := (← getUnsolvedGoals).filter (· != main)
    main.withContext do
      if ((← getLCtx).findFromUserName? h.getId).isNone then
        throwErrorAt h "case_eqs: there is no hypothesis `{h.getId}` in the main goal"
    let branches ← splitAndReduce h main
    let mut results : Array MVarId := #[]
    for branch in branches do
      let unique ← mkFreshUserName `h
      let renamed ← branch.withContext do
        match (← getLCtx).findFromUserName? h.getId with
        | some decl => return some (← branch.rename decl.fvarId unique)
        | none => return none
      let some start := renamed
        | results := results.push branch
          continue
      match ← destructHyps start [unique] with
      | none => pure ()
      | some (goal, remaining) =>
        let mut current := goal
        for name in remaining do
          current ← current.withContext do
            match (← getLCtx).findFromUserName? name with
            | some decl => current.rename decl.fvarId h.getId
            | none => return current
        results := results.push current
    setGoals (results.toList ++ others)

end Flapjack.ProofTactics

end
