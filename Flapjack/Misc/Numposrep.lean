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

/-- Original `num_from_oct_list_def`: an octal digit list, most significant
    digit first, to a number. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_from_oct_list_def"]
def numFromOctList (l : List Nat) : Nat := holL2n 8 l.reverse

/-- Original `num_from_dec_list_def`: a decimal digit list to a number. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_from_dec_list_def"]
def numFromDecList (l : List Nat) : Nat := holL2n 10 l.reverse

/-- Original `num_from_hex_list_def`: a hexadecimal digit list to a number. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_from_hex_list_def"]
def numFromHexList (l : List Nat) : Nat := holL2n 16 l.reverse

/-- Original `num_to_bin_list_def`: a number to binary digits, most significant
    digit first. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_to_bin_list_def"]
def numToBinList (n : Nat) : List Nat := (holN2l 2 n).reverse

/-- Original `num_to_oct_list_def`: a number to octal digits, most significant
    digit first. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_to_oct_list_def"]
def numToOctList (n : Nat) : List Nat := (holN2l 8 n).reverse

/-- Original `num_to_dec_list_def`: a number to decimal digits, most significant
    digit first. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_to_dec_list_def"]
def numToDecList (n : Nat) : List Nat := (holN2l 10 n).reverse

/-- Original `num_to_hex_list_def`: a number to hexadecimal digits, most
    significant digit first. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_to_hex_list_def"]
def numToHexList (n : Nat) : List Nat := (holN2l 16 n).reverse

/-- Original `BOOLIFY_def`: least-significant-bit-first Boolean expansion, with
    `DIV2 m` as `m / 2` and `ODD m` as `m % 2 = 1`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "BOOLIFY_def"]
def boolify : Nat → Nat → List Bool → List Bool
  | 0, _, a => a
  | n + 1, m, a => boolify n (m / 2) (decide (m % 2 = 1) :: a)

/-- Original `n2lA_def`: most-significant-digit-first digits built with an
    accumulator and a digit map, in HOL's argument order `A f b n`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2lA_def"]
def n2lA {α : Type} (acc : List α) (f : Nat → α) (b n : Nat) : List α :=
  if n < b ∨ b < 2 then f (n % b) :: acc
  else n2lA (f (n % b) :: acc) f b (n / b)
termination_by n
decreasing_by
  have _h : ¬ (n < b ∨ b < 2) := by assumption
  exact Nat.div_lt_self (by omega) (by omega)

/-- Accumulator form of `n2lA` for an arbitrary accumulator. -/
private theorem n2lA_n2l_aux {α : Type} (f : Nat → α) (b : Nat) (n : Nat) :
    ∀ (A : List α), n2lA A f b n = (holN2l b n).reverse.map f ++ A := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A
    rw [n2lA]
    split
    · rename_i h
      rw [holN2l, if_pos h]
      simp
    · rename_i h
      rw [holN2l, if_neg h]
      have hdiv : n / b < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / b) hdiv (f (n % b) :: A)]
      simp [List.reverse_cons, List.map_append, List.append_assoc]

/-- Original `n2lA_n2l`: the accumulator form maps `f` over the reversed digit
    list and appends the accumulator. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2lA_n2l"]
theorem n2lA_n2l {α : Type} (A : List α) (n : Nat) (f : Nat → α) (b : Nat) :
    n2lA A f b n = (holN2l b n).reverse.map f ++ A :=
  n2lA_n2l_aux f b n A

/-- Original `n2l_n2lA`: the digit list is the reverse of the accumulator form
    with the identity map. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2l_n2lA"]
theorem n2l_n2lA (b n : Nat) : holN2l b n = (n2lA [] id b n).reverse := by
  rw [n2lA_n2l]
  simp

/-- Original `l2n_APPEND`: appending digit lists adds the second list's value
    scaled by the base to the first list's length. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_APPEND"]
theorem l2n_APPEND (b : Nat) (l1 l2 : List Nat) :
    holL2n b (l1 ++ l2) = holL2n b l1 + b ^ l1.length * holL2n b l2 := by
  induction l1 with
  | nil => simp [holL2n]
  | cons x t ih =>
    simp only [List.cons_append, holL2n, ih, List.length_cons]
    rw [Nat.mul_add, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm b (b ^ t.length),
      Nat.mul_assoc]
    omega

/-- Original `l2n_SNOC_0`: a trailing zero digit does not change the value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_SNOC_0"]
theorem l2n_SNOC_0 (b : Nat) (ls : List Nat) (_hb : 0 < b) :
    holL2n b (ls ++ [0]) = holL2n b ls := by
  induction ls with
  | nil => simp [holL2n]
  | cons x t ih =>
    simp only [List.cons_append, holL2n, ih]

/-- Original `l2n_eq_0`: a digit list has value zero exactly when every digit is
    zero modulo the base. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_eq_0"]
theorem l2n_eq_0 (b : Nat) (hb : 0 < b) (l : List Nat) :
    holL2n b l = 0 ↔ ∀ x ∈ l, x % b = 0 := by
  induction l with
  | nil => simp [holL2n]
  | cons x t ih =>
    simp only [holL2n, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      obtain ⟨h1, h2⟩ := Nat.add_eq_zero_iff.mp h
      refine ⟨h1, ?_⟩
      rw [← ih]
      rcases Nat.mul_eq_zero.mp h2 with hb0 | hL
      · omega
      · exact hL
    · rintro ⟨hx, ht⟩
      rw [← ih] at ht
      rw [hx, ht]
      simp

/-- Original `l2n_n2l`: converting a number to digits and back is the identity
    for bases above one. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_n2l"]
theorem l2n_n2l (b n : Nat) (hb : 1 < b) : holL2n b (holN2l b n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [holN2l]
    split
    · rename_i h
      simp [holL2n]
      exact Nat.mod_eq_of_lt (by omega)
    · rename_i h
      rw [holL2n]
      have hdiv : n / b < n := Nat.div_lt_self (by omega) (by omega)
      rw [ih (n / b) hdiv]
      rw [Nat.mod_mod]
      exact Nat.mod_add_div n b

/-- Original `num_bin_list`: binary digits round-trip with their value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_bin_list"]
theorem num_bin_list : numFromBinList ∘ numToBinList = id := by
  funext n
  simp only [Function.comp_apply, numFromBinList, numToBinList, List.reverse_reverse]
  exact l2n_n2l 2 n (by decide)

/-- Original `num_oct_list`: octal digits round-trip with their value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_oct_list"]
theorem num_oct_list : numFromOctList ∘ numToOctList = id := by
  funext n
  simp only [Function.comp_apply, numFromOctList, numToOctList, List.reverse_reverse]
  exact l2n_n2l 8 n (by decide)

/-- Original `num_dec_list`: decimal digits round-trip with their value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_dec_list"]
theorem num_dec_list : numFromDecList ∘ numToDecList = id := by
  funext n
  simp only [Function.comp_apply, numFromDecList, numToDecList, List.reverse_reverse]
  exact l2n_n2l 10 n (by decide)

/-- Original `num_hex_list`: hexadecimal digits round-trip with their value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "num_hex_list"]
theorem num_hex_list : numFromHexList ∘ numToHexList = id := by
  funext n
  simp only [Function.comp_apply, numFromHexList, numToHexList, List.reverse_reverse]
  exact l2n_n2l 16 n (by decide)

end Flapjack
