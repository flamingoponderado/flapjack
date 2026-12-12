module

public import Flapjack.HolRef

@[expose] public section

/-!
Exact port of HOL's `error` result datatype and the `errorLog` monad
(`HOL/src/monad/more_monads/errorMonadScript.sml` and
`errorLogMonadScript.sml`).

`error = return 'a | error 'e` is rendered by `HolError` with the same two
constructors and arities; HOL's `return` is a Lean keyword, so the constructor
keeps the HOL name through Lean's identifier escape (`«return»`).  The monad
type `M = ('a,'e) error # 'w list` is the pair of that carrier and the warning
list, and `return`, `log`, `error`, `bind`, `silently` and `choice` are the six
definitions of the theory.  HOL's `##` pair map is written out componentwise,
so `(I ## APPEND ms1) (f u)` is `((f u).1, ms1 ++ (f u).2)`.

This is infrastructure for `panStatic`'s `static_check_*` family, whose bodies
are written in the `errorLog` monadic syntax.  -/

namespace Flapjack.Misc.ErrorLogMonad

/-- Exact port of HOL `errorMonad$error` (`errorMonadScript.sml:3-4`):
`error = return 'a | error 'e`, with the two constructors and arities kept. -/
@[hol "HOL/src/monad/more_monads/errorMonadScript.sml" "error"]
inductive HolError (α ε : Type) where
  | «return» (value : α)
  | error (message : ε)
  deriving Repr

/-- Exact port of HOL `errorLogMonad$M` (`errorLogMonadScript.sml:5`):
`M = ('a,'e) error # 'w list`, the result paired with the warning list. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "M"]
abbrev M (α ε W : Type) := HolError α ε × List W

/-- Exact port of HOL `return_def` (`errorLogMonadScript.sml:16-18`):
`return v = (emret v, [])`. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "return_def"]
def ret {α ε W : Type} (v : α) : M α ε W := (.«return» v, [])

/-- Exact port of HOL `log_def` (`errorLogMonadScript.sml:20-22`):
`log m = (emret (), [m])`. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "log_def"]
def log {ε W : Type} (m : W) : M Unit ε W := (.«return» (), [m])

/-- Exact port of HOL `error_def` (`errorLogMonadScript.sml:24-26`):
`error e = (errorMonad$error e, [])`. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "error_def"]
def error {α ε W : Type} (e : ε) : M α ε W := (.error e, [])

/-- Exact port of HOL `bind_def` (`errorLogMonadScript.sml:28-33`): a successful
    result continues with `f`, appending its warnings after the earlier ones; an
    error passes through with its own warnings. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "bind_def"]
def bind {α β ε W : Type} (m : M α ε W) (f : α → M β ε W) : M β ε W :=
  match m with
  | (.«return» u, ms1) =>
      let (r, ms2) := f u
      (r, ms1 ++ ms2)
  | (.error e, ms1) => (.error e, ms1)

/-- Exact port of HOL `silently_def` (`errorLogMonadScript.sml:58-60`):
    `silently M = (I ## K []) M`, dropping the second component of any pair. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "silently_def"]
def silently {α γ β : Type} (m : α × γ) : α × List β := (m.1, [])

/-- Exact port of HOL `choice_def` (`errorLogMonadScript.sml:62-67`): a
    successful `m1` is returned unchanged; on error `m2` runs with `m1`'s
    warnings prepended. -/
@[hol "HOL/src/monad/more_monads/errorLogMonadScript.sml" "choice_def"]
def choice {α β γ δ : Type} (m1 : M α δ γ) (m2 : M α β γ) : M α β γ :=
  match m1 with
  | (.«return» v, ms1) => (.«return» v, ms1)
  | (.error _e, ms1) => (m2.1, ms1 ++ m2.2)

end Flapjack.Misc.ErrorLogMonad
