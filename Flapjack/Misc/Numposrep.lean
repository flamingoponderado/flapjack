module

public import Flapjack.HolRef
public import Lean.Elab.Tactic.Omega

@[expose] public section

/-! Counterpart of pinned HOL numposrepScript numeric digit conversion. -/
namespace Flapjack

/-- Least-significant digit first, including literal HOL base-zero/base-one behavior. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2l_def"]
def holN2l (b n : Nat) : List Nat :=
  if n < b ∨ b < 2 then [n % b]
  else n % b :: holN2l b (n / b)
termination_by n
decreasing_by
  have _h : ¬ (n < b ∨ b < 2) := by assumption
  exact Nat.div_lt_self (by omega) (by omega)

/-- Exact HOL `l2n_def` (`HOL/src/list/src/numposrepScript.sml:16`): the value
    of a least-significant-digit-first numeral list in the given base.  The
    empty list is zero and a cons reduces every digit modulo the base. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_def"]
def holL2n (b : Nat) : List Nat → Nat
  | [] => 0
  | h :: t => h % b + b * holL2n b t

end Flapjack
