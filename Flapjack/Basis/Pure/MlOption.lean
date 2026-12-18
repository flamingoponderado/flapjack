module

public import Flapjack.HolRef

@[expose] public section

/-!
# `mloption`: pure functions for the `Option` basis module

Counterpart of `cakeml/basis/pure/mloptionScript.sml`. HOL's `SOME`/`NONE` are
Lean `some`/`none`, `OPTION_BIND` is `Option.bind`, and the `ordering`
constructors `LESS`/`EQUAL`/`GREATER` are Lean `Ordering.lt`/`eq`/`gt`.
-/

namespace Flapjack.Basis.Pure.MlOption

/-- Original `getOpt_def` (`mloptionScript.sml:10`): the value, or a default. -/
@[hol "cakeml/basis/pure/mloptionScript.sml" "getOpt_def"]
def getOpt {α : Type} : Option α → α → α
  | some v, _ => v
  | none, a => a

/-- Original `filter_def` (`mloptionScript.sml:15`): wrap a value when it
    satisfies the predicate. -/
@[hol "cakeml/basis/pure/mloptionScript.sml" "filter_def"]
def filter {α : Type} (f : α → Bool) (a : α) : Option α :=
  if f a then some a else none

/-- Original `mapPartial_def` (`mloptionScript.sml:19`): bind an option through
    a partial function. -/
@[hol "cakeml/basis/pure/mloptionScript.sml" "mapPartial_def"]
def mapPartial {α β : Type} (f : α → Option β) (opt : Option α) : Option β :=
  opt.bind f

/-- Original `compose_def` (`mloptionScript.sml:23`): compose a total function
    after a partial one. -/
@[hol "cakeml/basis/pure/mloptionScript.sml" "compose_def"]
def compose {α β γ : Type} (f : β → γ) (g : α → Option β) (a : α) : Option γ :=
  match g a with
  | none => none
  | some v => some (f v)

/-- Original `composePartial_def` (`mloptionScript.sml:29`): compose two partial
    functions. -/
@[hol "cakeml/basis/pure/mloptionScript.sml" "composePartial_def"]
def composePartial {α β γ : Type} (f : β → Option γ) (g : α → Option β) (a : α) :
    Option γ :=
  match g a with
  | none => none
  | some v => f v

/-- Original `compare_def` (`mloptionScript.sml:35`): order two options, with
    `none` first. -/
@[hol "cakeml/basis/pure/mloptionScript.sml" "compare_def"]
def compare {α β : Type} (f : α → β → Ordering) (x : Option α) (y : Option β) :
    Ordering :=
  match x with
  | none =>
    match y with
    | none => .eq
    | some _ => .lt
  | some vx =>
    match y with
    | none => .gt
    | some vy => f vx vy

end Flapjack.Basis.Pure.MlOption
