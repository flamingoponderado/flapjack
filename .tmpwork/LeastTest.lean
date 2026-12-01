import Mathlib.Tactic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

open Classical

namespace Flapjack

noncomputable def holLeast (s : Set Nat) : Nat := sInf s

noncomputable def leastFrom (P : Nat → Prop) (n : Nat) : Nat :=
  if h : ∃ x, P x ∧ n ≤ x then holLeast {x | P x ∧ n ≤ x} else holLeast {x | P x}

example (P : Nat → Prop) : holLeast {x | P x} = leastFrom P 0 := by
  classical
  unfold leastFrom
  by_cases h : ∃ x, P x ∧ 0 ≤ x
  · rw [dif_pos h]
    trace_state
    sorry
  · rw [dif_neg h]

end Flapjack
