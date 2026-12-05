module

public import Flapjack.HolRef
public import Flapjack.Misc.TestBit
public import Lean.Elab.Tactic.Omega
public import Mathlib.Data.List.Induction
public import Mathlib.Data.Nat.Log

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

/-- Original `l2n2`: the binary digit-list value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n2" 323]
def l2n2 (l : List Nat) : Nat := holL2n 2 l

/-- A list of zero digits has value zero. -/
private theorem l2n_replicate_zero (b h : Nat) (_hb : 0 < b) :
    holL2n b (List.replicate h 0) = 0 := by
  induction h with
  | zero => simp [holL2n]
  | succ n ih => simp [List.replicate_succ, holL2n, ih]

/-- Original `l2n_PAD_RIGHT_0`: padding a digit list on the right with zeros
    does not change its value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_PAD_RIGHT_0"]
theorem l2n_PAD_RIGHT_0 (b h : Nat) (ls : List Nat) (hb : 0 < b) :
    holL2n b (ls ++ List.replicate h 0) = holL2n b ls := by
  induction ls with
  | nil => simp [holL2n, l2n_replicate_zero b h hb]
  | cons x t ih => simp only [List.cons_append, holL2n, ih]

/-- Original `l2n_dropWhile_0`: dropping the trailing zero digits of a list does
    not change its value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_dropWhile_0"]
theorem l2n_dropWhile_0 (b : Nat) (ls : List Nat) (hb : 0 < b) :
    holL2n b ((ls.reverse.dropWhile (· = 0)).reverse) = holL2n b ls := by
  induction ls using List.reverseRecOn with
  | nil => simp [holL2n]
  | append_singleton xs x ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [List.dropWhile_cons]
    by_cases hx : x = 0
    · subst hx
      rw [if_pos (by decide)]
      rw [ih, l2n_SNOC_0 b xs hb]
    · rw [if_neg (by simp [hx])]
      simp

/-- Original `n2l_BOUND`: every digit produced by `n2l` is below the base. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2l_BOUND"]
theorem n2l_BOUND (b n : Nat) (hb : 0 < b) : ∀ x ∈ holN2l b n, x < b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [holN2l]
    split
    · rename_i h
      intro x hx
      simp only [List.mem_singleton] at hx
      rw [hx]
      exact Nat.mod_lt n hb
    · rename_i h
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Nat.mod_lt n hb
      · have hdiv : n / b < n := Nat.div_lt_self (by omega) (by omega)
        exact ih (n / b) hdiv x hx

/-- Original `LENGTH_n2l`: the digit list of a positive number has
    `LOG b n + 1` digits (HOL's specified `LOG` is `Nat.log` for bases above
    one, the same rendering as `LOG2` to `Nat.log2`). -/
@[hol "HOL/src/list/src/numposrepScript.sml" "LENGTH_n2l"]
theorem LENGTH_n2l (b n : Nat) (hb : 1 < b) :
    (holN2l b n).length = if n = 0 then 1 else Nat.log b n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [holN2l]
    split
    · rename_i h
      by_cases hn0 : n = 0
      · simp [hn0]
      · have hlog : Nat.log b n = 0 := by
          rw [Nat.log_eq_zero_iff]
          omega
        simp [hn0, hlog]
    · rename_i h
      have hb2 : b ≤ n := by omega
      have hpos : 0 < n := by omega
      have hdiv : n / b < n := Nat.div_lt_self hpos (by omega)
      rw [List.length_cons, ih (n / b) hdiv]
      have hq : n / b ≠ 0 := by
        have hpos2 : 0 < n / b := Nat.div_pos hb2 (by omega)
        omega
      rw [if_neg hq]
      have hn0 : n ≠ 0 := by omega
      rw [if_neg hn0, Nat.log_div_base]
      have hlog : 0 < Nat.log b n := Nat.log_pos hb hb2
      omega

end Flapjack
