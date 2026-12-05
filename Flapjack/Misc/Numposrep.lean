module

public import Flapjack.HolRef
public import Flapjack.Misc.TestBit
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

/-- Original `num_from_bin_list_def`: the value of a least-significant-digit-first
    binary numeral list. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_from_bin_list_def"]
def numFromBinList (l : List Nat) : Nat := holL2n 2 l.reverse

/-- Original `l2n_lt`: a base-`b` numeral list is below `b` to its length. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_lt"]
theorem l2n_lt (l : List Nat) (b : Nat) (hb : 0 < b) : holL2n b l < b ^ l.length := by
  induction l with
  | nil =>
    rw [holL2n, List.length_nil, Nat.pow_zero]
    omega
  | cons h t ih =>
    have hmod : h % b < b := Nat.mod_lt _ hb
    have hx : holL2n b t ≤ b ^ t.length - 1 := by omega
    have hstep : b * (b ^ t.length - 1) = b ^ (t.length + 1) - b := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.pow_succ']
    have hf : b * holL2n b t ≤ b ^ (t.length + 1) - b := by
      calc b * holL2n b t ≤ b * (b ^ t.length - 1) := Nat.mul_le_mul_left b hx
        _ = b ^ (t.length + 1) - b := hstep
    have hb_le : b ≤ b ^ (t.length + 1) := by
      calc b = b ^ 1 := (Nat.pow_one b).symm
        _ ≤ b ^ (t.length + 1) := Nat.pow_le_pow_right hb (by omega)
    have hsum : h % b + b * holL2n b t < b ^ (t.length + 1) := by
      calc h % b + b * holL2n b t < b + (b ^ (t.length + 1) - b) :=
            Nat.add_lt_add_of_lt_of_le hmod hf
        _ = b ^ (t.length + 1) := by omega
    rw [holL2n, List.length_cons]
    exact hsum

/-- Original `BIT_num_from_bin_list_leading` (`cakeml/misc/miscScript.sml`): a
    binary digit list shorter than `x` contributes no bit `x`.  HOL keeps the
    `EVERY` premise although its proof does not use it. -/
@[hol "cakeml/misc/miscScript.sml" "BIT_num_from_bin_list_leading"]
theorem bitNumFromBinListLeading (l : List Nat) (x : Nat)
    (prem : (∀ y ∈ l, y < 2) ∧ l.length ≤ x) :
    ¬ holBit x (numFromBinList l) := by
  obtain ⟨digits, bound⟩ := prem
  have hlt : numFromBinList l < 2 ^ l.length := by
    simpa [numFromBinList] using l2n_lt l.reverse 2 (by decide)
  have hpow : 2 ^ l.length ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) bound
  have hx : numFromBinList l < 2 ^ x := Nat.lt_of_lt_of_le hlt hpow
  simp [holBit, Nat.testBit_eq_false_of_lt hx]

end Flapjack
