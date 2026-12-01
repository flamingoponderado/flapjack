import Flapjack

local macro "m3" xs:elimTarget : tactic => `(tactic| rcases $xs with _ | ⟨a, _⟩)
example (xs : List Nat) : True := by
  have h : xs = [] ∨ ∃ a, xs = [a] := by
    cases xs with
    | nil => exact Or.inl rfl
    | cons a t => cases t with
      | nil => exact Or.inr ⟨a, rfl⟩
      | cons b t => exact Or.inr ⟨a, rfl⟩
  m3 xs
  all_goals trivial

local macro "m4" h:elimTarget : tactic => `(tactic| cases $h)
example (h : 1 = 1) : True := by
  m4 h
  trivial

local macro "m6" h:elimTarget : tactic => `(tactic| simp only [List.reverse_cons] at $h)
example (h : [1,2].reverse = [2,1]) : True := by
  m6 h
  trivial
