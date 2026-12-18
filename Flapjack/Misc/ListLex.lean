module

public import Flapjack.HolRef

@[expose] public section

/-!
# HOL `LLEX`

Exact port of `LLEX_def` (`HOL/src/list/src/listScript.sml:4415-4423`), the
lexicographic relation on lists that `mllist$collate_cpn_reln_thm` uses.

HOL's `LLEX R l1 l2` is Boolean-valued, so the Lean rendering returns `Bool`.
HOL's `l2 <> []` becomes `!(l2 == [])` and the `if h1 = h2` test uses the same
decidable equality as HOL's `if`.
-/

namespace Flapjack

/-- Exact HOL `LLEX_def`: `[]` is below every non-empty list, and for two
    conses the head comparison decides unless the heads are equal. -/
@[hol "HOL/src/list/src/listScript.sml" "LLEX_def"]
def holLLex {α : Type} [DecidableEq α] (R : α → α → Bool) : List α → List α → Bool
  | [], l2 => !(l2 == [])
  | h1 :: t1, l2 =>
      match l2 with
      | [] => false
      | h2 :: t2 =>
          if R h1 h2 then true else if h1 = h2 then holLLex R t1 t2 else false

/-- The `LLEX` empty-list clause. -/
theorem holLLex_nil {α : Type} [DecidableEq α] (R : α → α → Bool) (l2 : List α) :
    holLLex R [] l2 = !(l2 == []) := rfl

/-- The `LLEX` cons clause, casing on the second list. -/
theorem holLLex_cons {α : Type} [DecidableEq α] (R : α → α → Bool) (h1 : α)
    (t1 l2 : List α) :
    holLLex R (h1 :: t1) l2 =
      (match l2 with
        | [] => false
        | h2 :: t2 =>
            if R h1 h2 then true else if h1 = h2 then holLLex R t1 t2 else false) := rfl

/-- The `LLEX` clause for two conses. -/
theorem holLLex_cons_cons {α : Type} [DecidableEq α] (R : α → α → Bool) (h1 h2 : α)
    (t1 t2 : List α) :
    holLLex R (h1 :: t1) (h2 :: t2) =
      if R h1 h2 then true else if h1 = h2 then holLLex R t1 t2 else false := rfl

/-- The `LLEX` clause for a cons against the empty list. -/
theorem holLLex_cons_nil {α : Type} [DecidableEq α] (R : α → α → Bool) (h1 : α)
    (t1 : List α) : holLLex R (h1 :: t1) [] = false := rfl

end Flapjack
