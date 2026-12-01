import Flapjack

local macro "m2" ctor:ident : term => `(term| FlatSem.Value.litv (.$ctor 1))
#check m2 word8

local macro "m3" xs:ident : tactic => `(tactic| rcases $xs with _ | ⟨a, _⟩)

example (xs : List Nat) : True := by
  have h : xs = [] ∨ ∃ a, xs = [a] := by
    cases xs with
    | nil => exact Or.inl rfl
    | cons a t => cases t with
      | nil => exact Or.inr ⟨a, rfl⟩
      | cons b t => exact Or.inr ⟨a, rfl⟩
  m3 xs
  all_goals trivial

local macro "m4" h:ident : tactic => `(tactic| cases $h)

example (h : 1 = 1) : True := by
  m4 h
  trivial

local macro "m5" t:tactic : tactic => `(tactic| all_goals $t)
example (h : 1 = 1) (h2 : 2 = 2) : 1 = 1 ∧ 2 = 2 := by
  constructor
  m5 exact h
