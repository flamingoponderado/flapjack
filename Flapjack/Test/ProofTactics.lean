import Flapjack.Misc.ProofTactics.Cases

/-! Tests for the case tactics of `Flapjack/Misc/ProofTactics/Cases.lean`:
`close_cases`, `close_cases?` and `case_eqs`. Each test is a small proof that
must elaborate, or a `#guard_msgs` check of an error message. -/

namespace Flapjack.Test.ProofTactics

/-! ## `close_cases` -/

/-- The closer closes every case. -/
example (xs : List Nat) : xs ++ [] = xs := by
  cases xs
  close_cases => simp

/-- The docstring example: the named case is left for the text that follows. -/
theorem length_double (xs : List Nat) : (xs ++ xs).length = 2 * xs.length := by
  induction xs
  close_cases leaving cons => rfl
  case cons head tail ih =>
    simp only [List.length_append, List.length_cons]
    omega

inductive Color where
  | red | green | blue | black

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red
  | .black => .black

/-- A left case is not touched by the closer, even one the closer would
close, and left cases keep their original order. -/
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases leaving green black => rfl
  case green => rfl
  case black => rfl

/-- A closer of several tactics, and goals other than induction cases. -/
example (a b : Nat) (h : a = b) : a + 0 = b ∧ b = a := by
  refine ⟨?forward, ?backward⟩
  close_cases =>
    subst h
    simp

/-- A failing closer changes nothing in the case it could not close. -/
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases leaving black =>
    show Color.next _ = _
    rfl
  case black =>
    show Color.black.next.next.next = Color.black
    rfl

-- The error names every case that stays open and shows why.
/--
error: close_cases: 2 of 4 goals stay open. Name them after `leaving` or strengthen the closer.

case `green`:
  not routine
  case green
  h : Color.green ≠ Color.red
  ⊢ Color.green.next = Color.green

case `blue`:
  not routine
  case blue
  h : Color.blue ≠ Color.red
  ⊢ Color.blue.next = Color.blue
-/
#guard_msgs in
example (c : Color) (h : c ≠ .red) : c.next = c := by
  cases c
  close_cases leaving red =>
    first
    | rfl
    | fail "not routine"
  case red => exact absurd rfl h

-- A closer that makes progress without closing the goal is a failure, and
-- the goals it left are shown.
/--
error: close_cases: 1 of 2 goals stay open. Name them after `leaving` or strengthen the closer.

case `cons`:
  the closer left
    case cons.right
    head✝ : Nat
    tail✝ : List Nat
    ⊢ (head✝ :: tail✝).length = (head✝ :: tail✝).length + 0
-/
#guard_msgs in
example (xs : List Nat) : True ∧ xs.length = xs.length + 0 := by
  cases xs
  close_cases leaving nil =>
    constructor
    trivial
  case nil => exact ⟨trivial, rfl⟩

-- A name after `leaving` must select an open case.
/--
error: close_cases: there is no open case `purple` to leave
-/
#guard_msgs in
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases leaving purple => rfl

-- `close_cases?` keeps what the closer cannot close and suggests the call
-- that records it.
/--
info: Try this:
  [apply] close_cases leaving cons => rfl
-/
#guard_msgs in
example (xs : List Nat) : (xs ++ xs).length = 2 * xs.length := by
  induction xs
  close_cases? => rfl
  case cons head tail ih =>
    simp only [List.length_append, List.length_cons]
    omega

-- When nothing stays open the suggestion has no `leaving`.
/--
info: Try this:
  [apply] close_cases => rfl
-/
#guard_msgs in
example (c : Color) : c.next.next.next = c := by
  cases c
  close_cases? => rfl

/-! ## `case_eqs` -/

/-- The docstring example. -/
example (f : Nat → Option Nat) (x y : Nat)
    (h : (match f x with | some v => some (v, x) | none => none) = some (y, 3)) :
    f x = some y := by
  case_eqs at h
  assumption

/-- Nested matches and an `if`; the error branches are closed and the result
variables are substituted. -/
example (f g : Nat → Option Nat) (x : Nat) (result : Option Nat) (state : Nat)
    (h : (match f x with
          | none => (none, x)
          | some v =>
            match g v with
            | none => (none, x)
            | some w => if w = 0 then (none, x) else (some w, x + 1)) = (result, state)) :
    result = none ∨ state = x + 1 := by
  case_eqs at h
  close_cases => simp

/-- Conjunctions and existentials in the hypothesis are destructed; the
variable equation is substituted and the rest keeps the name `h`. -/
example (p : Nat → Prop) (a b : Nat) (h : ∃ c, a = c ∧ p c ∧ b = c) : p b := by
  case_eqs at h
  exact h

/-- A hypothesis that equates different constructors closes the goal. -/
example (x : Nat) (h : (if x = 0 then some x else none) = none) : x ≠ 0 := by
  case_eqs at h
  assumption

/-- Only the main goal is analysed. -/
example (o : Option Nat) (h : (match o with | some v => v | none => 0) = 5) :
    (o = some 5 ∨ o = none) ∧ True := by
  constructor
  case_eqs at h
  case h_1 => exact Or.inl rfl
  case right => trivial

/-- Nothing to do is not an error. -/
example (a b : Nat) (f : Nat → Nat) (h : f a = f b) : f b = f a := by
  case_eqs at h
  exact h.symm

-- An unknown hypothesis is an error at its name.
/--
error: case_eqs: there is no hypothesis `missing` in the main goal
-/
#guard_msgs in
example (a : Nat) (h : a = 1) : a = 1 := by
  case_eqs at missing

end Flapjack.Test.ProofTactics
