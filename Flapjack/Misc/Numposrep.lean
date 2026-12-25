module

public import Flapjack.HolRef
public import Flapjack.Misc.TestBit
public import Flapjack.Misc.ListEl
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
      rw [holN2l, ite_eq_left h]
      simp
    · rename_i h
      rw [holN2l, ite_eq_right h]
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
      rw [ite_eq_left (by decide)]
      rw [ih, l2n_SNOC_0 b xs hb]
    · rw [ite_eq_right (by simp [hx])]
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
      rw [ite_eq_right hq]
      have hn0 : n ≠ 0 := by omega
      rw [ite_eq_right hn0, Nat.log_div_base]
      have hlog : 0 < Nat.log b n := Nat.log_pos hb hb2
      omega

/-- Every digit list whose entries are below the base has at most `LOG` digits. -/
private theorem LENGTH_l2n_aux (b : Nat) (hb : 1 < b) :
    ∀ l : List Nat, (∀ x ∈ l, x < b) → holL2n b l ≠ 0 →
      Nat.log b (holL2n b l) + 1 ≤ l.length := by
  intro l
  induction l with
  | nil =>
    intro _ hne
    exact absurd rfl hne
  | cons x t ih =>
    intro hbound hne
    have hx : x < b := hbound x (by simp)
    have htbound : ∀ y ∈ t, y < b := fun y hy => hbound y (by simp [hy])
    have hxmod : x % b = x := Nat.mod_eq_of_lt hx
    simp only [holL2n, List.length_cons] at hne ⊢
    rw [hxmod] at hne ⊢
    by_cases hL : holL2n b t = 0
    · rw [hL] at hne ⊢
      simp only [Nat.mul_zero, Nat.add_zero] at hne ⊢
      have hlog : Nat.log b x = 0 := by
        rw [Nat.log_eq_zero_iff]
        omega
      omega
    · have ih' := ih htbound hL
      have hvdiv : (x + b * holL2n b t) / b = holL2n b t := by
        rw [Nat.add_mul_div_left x _ (by omega), Nat.div_eq_of_lt hx]
        simp
      have hb_le : b ≤ x + b * holL2n b t := by
        have hLpos : 0 < holL2n b t := Nat.pos_of_ne_zero hL
        have hmul : b * 1 ≤ b * holL2n b t := Nat.mul_le_mul_left b hLpos
        omega
      have hlogpos : 0 < Nat.log b (x + b * holL2n b t) := Nat.log_pos hb hb_le
      have hlog : Nat.log b (x + b * holL2n b t) = Nat.log b (holL2n b t) + 1 := by
        have hd := Nat.log_div_base b (x + b * holL2n b t)
        rw [hvdiv] at hd
        omega
      omega

/-- Original `LENGTH_l2n`: a nonzero digit list of digits below the base has at
    most `LOG` digits. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "LENGTH_l2n"]
theorem LENGTH_l2n (b : Nat) (l : List Nat)
    (h : 1 < b ∧ (∀ x ∈ l, x < b) ∧ holL2n b l ≠ 0) :
    Nat.log b (holL2n b l) + 1 ≤ l.length := by
  obtain ⟨hb, hbound, hne⟩ := h
  exact LENGTH_l2n_aux b hb l hbound hne

/-- The digit at position `x` of the digit list is the `x`-th base-`b` digit. -/
private theorem l2n_DIGIT_aux (b : Nat) (hb : 1 < b) (l : List Nat) (x : Nat)
    (hbound : ∀ y ∈ l, y < b) (hx : x < l.length) :
    (holL2n b l / b ^ x) % b = l[x] := by
  induction l generalizing x with
  | nil => exact absurd hx (by simp)
  | cons y t ih =>
    have hy : y < b := hbound y (by simp)
    cases x with
    | zero =>
      simp [holL2n, Nat.mod_eq_of_lt hy]
    | succ k =>
      have hk : k < t.length := by
        simp only [List.length_cons] at hx
        omega
      have htbound : ∀ z ∈ t, z < b := fun z hz => hbound z (by simp [hz])
      have hv : holL2n b (y :: t) / b = holL2n b t := by
        simp only [holL2n]
        rw [Nat.mod_eq_of_lt hy, Nat.add_mul_div_left y _ (by omega), Nat.div_eq_of_lt hy]
        simp
      have hgoal := ih k htbound hk
      simp only [List.getElem_cons_succ]
      rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul, hv]
      exact hgoal

/-- Original `l2n_DIGIT`: the digit list entry at `x` is the `x`-th base digit
    of the value. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_DIGIT"]
theorem l2n_DIGIT (b : Nat) (l : List Nat) (x : Nat)
    (h : 1 < b ∧ (∀ y ∈ l, y < b) ∧ x < l.length) :
    (holL2n b l / b ^ x) % b = l[x] := by
  obtain ⟨hb, hbound, hx⟩ := h
  exact l2n_DIGIT_aux b hb l x hbound hx

/-- The digit-list entry at `x` is the `x`-th base digit of the number. -/
private theorem EL_n2l_aux (b : Nat) (hb : 1 < b) (n : Nat) :
    ∀ (x : Nat), x < (holN2l b n).length →
      (holN2l b n)[x]? = some ((n / b ^ x) % b) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hx
    rw [holN2l] at hx ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hx
      have hn : n < b := by omega
      simp only [List.length_singleton] at hx
      have hx0 : x = 0 := by omega
      subst hx0
      simp only [Nat.pow_zero, Nat.div_one, List.getElem?_cons_zero]
    · rename_i h
      rw [ite_eq_right h] at hx
      have hdiv : n / b < n := Nat.div_lt_self (by omega) (by omega)
      cases x with
      | zero =>
        simp only [Nat.pow_zero, Nat.div_one, List.getElem?_cons_zero]
      | succ k =>
        simp only [List.length_cons] at hx
        have hk : k < (holN2l b (n / b)).length := by omega
        rw [List.getElem?_cons_succ, ih (n / b) hdiv k hk]
        simp only [Nat.pow_succ', ← Nat.div_div_eq_div_mul]

/-- Original `EL_n2l`: the digit list entry at `x` is the `x`-th base digit of
    the number. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "EL_n2l"]
theorem EL_n2l (b x n : Nat)
    (h : 1 < b ∧ x < (holN2l b n).length) :
    (holN2l b n)[x] = (n / b ^ x) % b := by
  obtain ⟨hb, hx⟩ := h
  have hsome := EL_n2l_aux b hb n x hx
  rwa [List.getElem?_eq_getElem hx, Option.some.injEq] at hsome

/-- Original `BIT_l2n_2`: bit `x` of a binary digit list's value is set exactly
    when the list has an entry `x` equal to one. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "BIT_l2n_2"]
theorem BIT_l2n_2 (x : Nat) (l : List Nat) (h : ∀ y ∈ l, y < 2) :
    holBit x (holL2n 2 l) ↔ x < l.length ∧ holEl x l = 1 := by
  have hbitEq : (holBit x (holL2n 2 l) = true) ↔ (holL2n 2 l / 2 ^ x) % 2 = 1 := by
    simp [holBit, Nat.testBit_eq_decide_div_mod_eq]
  by_cases hx : x < l.length
  · rw [holEl_eq_getElem x l hx]
    rw [hbitEq, l2n_DIGIT 2 l x ⟨by decide, h, hx⟩]
    exact ⟨fun h1 => ⟨hx, h1⟩, fun h1 => h1.2⟩
  · have hfalse : holBit x (holL2n 2 l) = false := by
      have hlt := l2n_lt l 2 (by decide)
      have hle : 2 ^ l.length ≤ 2 ^ x := Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hlt hle)
    rw [hfalse]
    simp [hx]

/-- Original `l2n_2_neg`: negating every bit of a binary digit list complements
    its value in `2 ^ LENGTH ls`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_2_neg"]
theorem l2n_2_neg (ls : List Nat) (h : ∀ x ∈ ls, x < 2) :
    holL2n 2 (ls.map (fun x => 1 - x)) = 2 ^ ls.length - (holL2n 2 ls + 1) := by
  induction ls with
  | nil => simp [holL2n]
  | cons x t ih =>
    have hx : x < 2 := h x (by simp)
    have ht : ∀ y ∈ t, y < 2 := fun y hy => h y (by simp [hy])
    have ih' := ih ht
    have hlt := l2n_lt t 2 (by decide)
    simp only [List.map_cons, holL2n, List.length_cons]
    rw [ih', Nat.pow_succ']
    have hx01 : x = 0 ∨ x = 1 := by omega
    rcases hx01 with rfl | rfl
    · simp only [Nat.reduceSub, Nat.zero_mod]
      rw [Nat.mul_sub]
      omega
    · simp only [Nat.sub_self, Nat.zero_mod]
      rw [Nat.mul_sub]
      omega

/-- Original `n2lA_10`: the base-ten specialization of the accumulator form. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2lA_10"]
theorem n2lA_10 {α : Type} (A : List α) (f : Nat → α) (n : Nat) :
    n2lA A f 10 n = if n < 10 then f n :: A else n2lA (f (n % 10) :: A) f 10 (n / 10) := by
  conv_lhs => rw [n2lA]
  simp only [Nat.reduceLT, or_false]
  by_cases h : n < 10
  · rw [ite_eq_left h, ite_eq_left h, Nat.mod_eq_of_lt h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- HOL's local `MOD_EQ_0_0`: a number below the base whose remainder is zero
    is zero. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "MOD_EQ_0_0"]
theorem MOD_EQ_0_0 (n b : Nat) (_hb : 0 < b) (hmod : n % b = 0) (hlt : n < b) :
    n = 0 := by
  rw [Nat.mod_eq_of_lt hlt] at hmod
  exact hmod

/-- HOL's local `LOG_DIV_LESS`: dividing by the base decreases `LOG`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "LOG_DIV_LESS"]
theorem LOG_DIV_LESS (b n : Nat) (h : b ≤ n ∧ 1 < b) :
    Nat.log b (n / b) < Nat.log b n := by
  obtain ⟨hbn, hb⟩ := h
  have hpos : 0 < Nat.log b n := Nat.log_pos hb hbn
  have hd := Nat.log_div_base b n
  omega

/-- HOL's local `lem`: one more digit never shortens the digit list. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "lem" 148]
theorem n2l_div_length_lem (b n : Nat) (hb : 1 < b) :
    (holN2l b n).length - 1 ≤ (holN2l b (n / b)).length := by
  rw [LENGTH_n2l b n hb, LENGTH_n2l b (n / b) hb]
  split
  · omega
  · rename_i hn
    split
    · rename_i hq
      have hlt : n < b := (Nat.div_eq_zero_iff_lt (by omega)).mp hq
      have hlog : Nat.log b n = 0 := by
        rw [Nat.log_eq_zero_iff]
        omega
      omega
    · rename_i hq
      rw [Nat.log_div_base]
      omega

/-- HOL's local `EXP_MONO`: a number below `b ^ m` stays below `b ^ n` for
    `m < n`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "EXP_MONO"]
theorem EXP_MONO (b m n x : Nat) (h : 1 < b ∧ m < n ∧ x < b ^ m) :
    b ^ m + x < b ^ n := by
  obtain ⟨hb, hmn, hx⟩ := h
  have hb2 : 2 ≤ b := by omega
  have hstep : b ^ (m + 1) ≤ b ^ n := Nat.pow_le_pow_right (by omega) hmn
  have hmul : b ^ m * 2 ≤ b ^ m * b := Nat.mul_le_mul_left _ hb2
  calc b ^ m + x < b ^ m + b ^ m := by omega
    _ = b ^ m * 2 := by omega
    _ ≤ b ^ m * b := hmul
    _ = b ^ (m + 1) := (Nat.pow_succ b m).symm
    _ ≤ b ^ n := hstep

/-- HOL's local `l2n_b_1`: the single digit one has value one. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_b_1"]
theorem l2n_b_1 (b : Nat) (hb : 1 < b) : holL2n b [1] = 1 := by
  simp only [holL2n, Nat.mod_eq_of_lt hb, Nat.mul_zero, Nat.add_zero]

/-- HOL's local `l2n2_empty`: the empty binary digit list is zero. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n2_empty"]
theorem l2n2_empty : l2n2 [] = 0 := by
  simp [l2n2, holL2n]

/-- HOL's local `l2n2_cons0`: a leading zero digit doubles the value (HOL's
    `iDUB` is `2 * n`). -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n2_cons0"]
theorem l2n2_cons0 (t : List Nat) : l2n2 (0 :: t) = 2 * l2n2 t := by
  simp only [l2n2, holL2n, Nat.zero_mod, Nat.zero_add]

/-- HOL's local `l2n2_cons1`: a leading one digit adds one to twice the value
    (HOL's `BIT1` is `2 * n + 1`). -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n2_cons1"]
theorem l2n2_cons1 (t : List Nat) : l2n2 (1 :: t) = 2 * l2n2 t + 1 := by
  simp only [l2n2, holL2n, Nat.mod_eq_of_lt (by decide : 1 < 2), Nat.add_comm]

/-- Two digit lists of equal length with equal values have equal entries. -/
private theorem l2n_eq_of_length {b : Nat} (hb : 1 < b) {l1 l2 : List Nat}
    (hlen : l1.length = l2.length)
    (hbnd : ∀ x ∈ l1, x < b) (hbnd2 : ∀ x ∈ l2, x < b)
    (hval : holL2n b l1 = holL2n b l2) : l1 = l2 := by
  apply List.ext_getElem (by omega)
  intro i h1 h2
  have h1' := l2n_DIGIT b l1 i ⟨hb, hbnd, h1⟩
  have h2' := l2n_DIGIT b l2 i ⟨hb, hbnd2, h2⟩
  rw [← hval] at h2'
  rw [← h1', ← h2']

/-- Appending a singleton makes it the `holLast` entry. -/
private theorem holLast_append_singleton {α : Type} [Nonempty α] (xs : List α) (x : α) :
    holLast (xs ++ [x]) = x := by
  induction xs with
  | nil => simp [holLast]
  | cons y ys ih =>
    rw [List.cons_append, holLast_cons]
    rw [ite_eq_right (by simp), ih]

/-- Original `LOG_l2n`: a digit list ending in a nonzero digit has `LOG` equal
    to its length minus one. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "LOG_l2n"]
theorem LOG_l2n (b : Nat) (l : List Nat) (hb : 1 < b)
    (h : l ≠ [] ∧ 0 < holLast l ∧ ∀ x ∈ l, x < b) :
    Nat.log b (holL2n b l) = l.length - 1 := by
  obtain ⟨hne, hlast, hbnd⟩ := h
  induction l using List.reverseRecOn with
  | nil => exact absurd rfl hne
  | append_singleton xs x ih =>
    rw [holLast_append_singleton xs x] at hlast
    have hx : x < b := hbnd x (by simp)
    have hxval : holL2n b [x] = x := by
      simp only [holL2n, Nat.mod_eq_of_lt hx, Nat.mul_zero, Nat.add_zero]
    rw [l2n_APPEND, hxval]
    rw [List.length_append, List.length_singleton]
    have hxs : holL2n b xs < b ^ xs.length := l2n_lt xs b (by omega)
    have hb2 : 2 ≤ b := by omega
    have hge : b ^ xs.length ≤ holL2n b xs + b ^ xs.length * x := by
      have hone : b ^ xs.length * 1 ≤ b ^ xs.length * x := Nat.mul_le_mul_left _ hlast
      omega
    have hlt : holL2n b xs + b ^ xs.length * x < b ^ (xs.length + 1) := by
      have hxle : x ≤ b - 1 := by omega
      have hmul : b ^ xs.length * x ≤ b ^ xs.length * (b - 1) :=
        Nat.mul_le_mul_left _ hxle
      have hstep : b ^ xs.length + b ^ xs.length * (b - 1) = b ^ xs.length * b := by
        have hb1 : 1 + (b - 1) = b := by omega
        calc b ^ xs.length + b ^ xs.length * (b - 1)
            = b ^ xs.length * 1 + b ^ xs.length * (b - 1) := by rw [Nat.mul_one]
          _ = b ^ xs.length * (1 + (b - 1)) := by rw [Nat.mul_add]
          _ = b ^ xs.length * b := by rw [hb1]
      calc holL2n b xs + b ^ xs.length * x
          < b ^ xs.length + b ^ xs.length * (b - 1) := by omega
        _ = b ^ xs.length * b := hstep
        _ = b ^ (xs.length + 1) := (Nat.pow_succ b xs.length).symm
    rw [Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
    constructor
    · exact hge
    · exact hlt

/-- The digits above `LOG` are zero, so truncating at `LOG + 1` keeps the
    value. -/
private theorem l2n_take_log (b : Nat) (l : List Nat) (hb : 1 < b)
    (hbnd : ∀ x ∈ l, x < b) (_hne : holL2n b l ≠ 0) :
    holL2n b (l.take (Nat.log b (holL2n b l) + 1)) = holL2n b l := by
  have hloglt : holL2n b l < b ^ (Nat.log b (holL2n b l) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) _
  have hdrop : holL2n b (l.drop (Nat.log b (holL2n b l) + 1)) = 0 := by
    rw [l2n_eq_0 b (by omega)]
    intro y hy
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy
    rw [List.length_drop] at hj
    rw [List.getElem_drop]
    have hdigit := l2n_DIGIT b l (Nat.log b (holL2n b l) + 1 + j)
      ⟨hb, hbnd, by omega⟩
    have hbig : holL2n b l < b ^ (Nat.log b (holL2n b l) + 1 + j) := by
      calc holL2n b l < b ^ (Nat.log b (holL2n b l) + 1) := hloglt
        _ ≤ b ^ (Nat.log b (holL2n b l) + 1 + j) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    rw [Nat.div_eq_of_lt hbig, Nat.zero_mod] at hdigit
    rw [← hdigit, Nat.zero_mod]
  have hsplit := l2n_APPEND b (l.take (Nat.log b (holL2n b l) + 1))
    (l.drop (Nat.log b (holL2n b l) + 1))
  rw [List.take_append_drop] at hsplit
  rw [hdrop, Nat.mul_zero, Nat.add_zero] at hsplit
  exact hsplit.symm

/-- Original `n2l_l2n`: converting a digit list to a number and back returns
    the leading `LOG + 1` digits (HOL also proves the `[local]` general form
    with an explicit value `n`; this is its instantiation at `n = l2n b l`). -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2l_l2n" 200]
theorem n2l_l2n (b : Nat) (l : List Nat)
    (h : 1 < b ∧ ∀ x ∈ l, x < b) :
    holN2l b (holL2n b l) =
      if holL2n b l = 0 then [0] else l.take (Nat.log b (holL2n b l) + 1) := by
  obtain ⟨hb, hbnd⟩ := h
  by_cases hne : holL2n b l = 0
  · rw [ite_eq_left hne, hne]
    rw [holN2l]
    rw [ite_eq_left (Or.inl (by omega)), Nat.zero_mod]
  · rw [ite_eq_right hne]
    have hk : (holN2l b (holL2n b l)).length = Nat.log b (holL2n b l) + 1 := by
      rw [LENGTH_n2l b _ hb, ite_eq_right hne]
    have hk2 : (l.take (Nat.log b (holL2n b l) + 1)).length =
        Nat.log b (holL2n b l) + 1 := by
      rw [List.length_take]
      have := LENGTH_l2n b l ⟨hb, hbnd, hne⟩
      omega
    refine l2n_eq_of_length hb (by omega) ?_ ?_ ?_
    · exact n2l_BOUND b _ (by omega)
    · intro x hx
      exact hbnd x (List.mem_of_mem_take hx)
    · rw [l2n_n2l b _ hb]
      exact (l2n_take_log b l hb hbnd hne).symm

/-- Original `BIT_num_from_bin_list`: bit `x` of a binary digit list's value is
    the entry at `x` of the reversed list. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "BIT_num_from_bin_list"]
theorem BIT_num_from_bin_list (x : Nat) (l : List Nat)
    (h : (∀ y ∈ l, y < 2) ∧ x < l.length) :
    holBit x (numFromBinList l) ↔ holEl x l.reverse = 1 := by
  obtain ⟨hbnd, hx⟩ := h
  have hbnd' : ∀ y ∈ l.reverse, y < 2 := fun y hy => hbnd y (List.mem_reverse.mp hy)
  have hlen : x < l.reverse.length := by simpa using hx
  rw [numFromBinList, BIT_l2n_2 x l.reverse hbnd',
    holEl_eq_getElem x l.reverse hlen]
  exact ⟨fun h1 => h1.2, fun h1 => ⟨hlen, h1⟩⟩

/-- Original `EL_num_to_bin_list`: the reversed binary digit list of `n` has
    bit `x` of `n` at position `x` (HOL's `BITV n x` is `BITS x x n`). -/
@[hol "HOL/src/list/src/numposrepScript.sml" "EL_num_to_bin_list"]
theorem EL_num_to_bin_list (x n : Nat) (h : x < (numToBinList n).length) :
    holEl x (numToBinList n).reverse = holBitv n x := by
  have hrev : (numToBinList n).reverse = holN2l 2 n := by
    simp [numToBinList]
  have hlen : x < (holN2l 2 n).length := by
    rw [← hrev, List.length_reverse]
    exact h
  rw [hrev, holEl_eq_getElem x (holN2l 2 n) hlen]
  rw [EL_n2l 2 x n ⟨by decide, hlen⟩]
  rfl

/-- Original `l2n_max`: the maximal value of a digit list is all `b - 1`
    digits. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_max"]
theorem l2n_max (b : Nat) (hb : 0 < b) :
    ∀ ls : List Nat, holL2n b ls = b ^ ls.length - 1 ↔ ∀ x ∈ ls, x % b = b - 1 := by
  intro ls
  induction ls with
  | nil =>
    simp [holL2n]
  | cons h t ih =>
    simp only [holL2n, List.length_cons, Nat.pow_succ', List.mem_cons, forall_eq_or_imp]
    have hX : 1 ≤ b ^ t.length := Nat.one_le_pow _ _ hb
    have hsplit : b * (b ^ t.length - 1) + (b - 1) = b * b ^ t.length - 1 := by
      have hble : b ≤ b * b ^ t.length := by
        have h1 : b * 1 ≤ b * b ^ t.length := Nat.mul_le_mul_left b hX
        simpa using h1
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      omega
    constructor
    · intro hv
      have h2 : (h % b + b * holL2n b t) % b = b - 1 := by
        rw [hv, ← hsplit, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have h1 : (h % b + b * holL2n b t) % b = h % b := by
        rw [Nat.add_mul_mod_self_left (h % b) b (holL2n b t), Nat.mod_mod]
      have hmod : h % b = b - 1 := by omega
      have hval : holL2n b t = b ^ t.length - 1 := by
        have hsum : h % b + b * holL2n b t = b * (b ^ t.length - 1) + (b - 1) := by
          rw [hv, hsplit]
        have hbb : b * holL2n b t = b * (b ^ t.length - 1) := by omega
        exact Nat.mul_left_cancel hb hbb
      exact ⟨hmod, ih.mp hval⟩
    · rintro ⟨hh, ht⟩
      have hval : holL2n b t = b ^ t.length - 1 := ih.mpr ht
      rw [hval, hh, ← hsplit]
      omega

/-- Original `l2n_11`: appending the digit one separates digit lists. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_11"]
theorem l2n_11 (b : Nat) (l1 l2 : List Nat)
    (h : 1 < b ∧ (∀ x ∈ l1, x < b) ∧ (∀ x ∈ l2, x < b)) :
    holL2n b (l1 ++ [1]) = holL2n b (l2 ++ [1]) ↔ l1 = l2 := by
  obtain ⟨hb, hb1, hb2⟩ := h
  have hv1 : holL2n b (l1 ++ [1]) = holL2n b l1 + b ^ l1.length := by
    rw [l2n_APPEND, l2n_b_1 b hb, Nat.mul_one]
  have hv2 : holL2n b (l2 ++ [1]) = holL2n b l2 + b ^ l2.length := by
    rw [l2n_APPEND, l2n_b_1 b hb, Nat.mul_one]
  have hlt1 : holL2n b l1 < b ^ l1.length := l2n_lt l1 b (by omega)
  have hlt2 : holL2n b l2 < b ^ l2.length := l2n_lt l2 b (by omega)
  have hb2' : 2 ≤ b := by omega
  constructor
  · intro heq
    rw [hv1, hv2] at heq
    have hlen : l1.length = l2.length := by
      rcases Nat.lt_trichotomy l1.length l2.length with hlt | heqlen | hgt
      · exfalso
        have hmono : b ^ (l1.length + 1) ≤ b ^ l2.length :=
          Nat.pow_le_pow_right (by omega) hlt
        have hstep : b ^ l1.length * 2 ≤ b ^ (l1.length + 1) := by
          rw [Nat.pow_succ', Nat.mul_comm b (b ^ l1.length)]
          exact Nat.mul_le_mul_left _ hb2'
        rw [Nat.pow_succ'] at hmono hstep
        omega
      · exact heqlen
      · exfalso
        have hmono : b ^ (l2.length + 1) ≤ b ^ l1.length :=
          Nat.pow_le_pow_right (by omega) hgt
        have hstep : b ^ l2.length * 2 ≤ b ^ (l2.length + 1) := by
          rw [Nat.pow_succ', Nat.mul_comm b (b ^ l2.length)]
          exact Nat.mul_le_mul_left _ hb2'
        rw [Nat.pow_succ'] at hmono hstep
        omega
    have hval : holL2n b l1 = holL2n b l2 := by
      rw [hlen] at heq
      omega
    exact l2n_eq_of_length hb hlen hb1 hb2 hval
  · intro heq
    rw [heq]

/-- Original `LOG_l2n_dropWhile`: `LOG` counts the digits left after dropping
    the trailing zeros. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "LOG_l2n_dropWhile"]
theorem LOG_l2n_dropWhile (b : Nat) (l : List Nat)
    (h : 1 < b ∧ (∃ y ∈ l, y ≠ 0) ∧ ∀ x ∈ l, x < b) :
    Nat.log b (holL2n b l) = (l.reverse.dropWhile (· = 0)).length - 1 := by
  obtain ⟨hb, hex, hbnd⟩ := h
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨y, hy, _⟩ := hex
    simp at hy
  | append_singleton xs x ih =>
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.dropWhile_cons]
    by_cases hx0 : x = 0
    · rw [ite_eq_left (by simp [hx0])]
      have hxval : holL2n b [x] = 0 := by
        rw [hx0]
        simp [holL2n]
      rw [l2n_APPEND, hxval, Nat.mul_zero, Nat.add_zero]
      have hex' : ∃ y ∈ xs, y ≠ 0 := by
        obtain ⟨y, hy, hy0⟩ := hex
        rw [List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | hy
        · exact ⟨y, hy, hy0⟩
        · exact absurd (hy.trans hx0) hy0
      exact ih hex' (fun y hy => hbnd y (by simp [hy]))
    · rw [ite_eq_right (by simp [hx0])]
      have hx : x < b := hbnd x (by simp)
      have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
      have hxval : holL2n b [x] = x := by
        simp only [holL2n, Nat.mod_eq_of_lt hx, Nat.mul_zero, Nat.add_zero]
      rw [l2n_APPEND, hxval]
      have hlen : (x :: xs.reverse).length - 1 = xs.length := by
        simp
      have hxs : holL2n b xs < b ^ xs.length := l2n_lt xs b (by omega)
      have hge : b ^ xs.length ≤ holL2n b xs + b ^ xs.length * x := by
        have hone : b ^ xs.length * 1 ≤ b ^ xs.length * x := Nat.mul_le_mul_left _ hxpos
        omega
      have hlt : holL2n b xs + b ^ xs.length * x < b ^ (xs.length + 1) := by
        have hxle : x ≤ b - 1 := by omega
        have hmul : b ^ xs.length * x ≤ b ^ xs.length * (b - 1) :=
          Nat.mul_le_mul_left _ hxle
        have hstep : b ^ xs.length + b ^ xs.length * (b - 1) = b ^ xs.length * b := by
          have hb1 : 1 + (b - 1) = b := by omega
          calc b ^ xs.length + b ^ xs.length * (b - 1)
              = b ^ xs.length * 1 + b ^ xs.length * (b - 1) := by rw [Nat.mul_one]
            _ = b ^ xs.length * (1 + (b - 1)) := by rw [Nat.mul_add]
            _ = b ^ xs.length * b := by rw [hb1]
        calc holL2n b xs + b ^ xs.length * x
            < b ^ xs.length + b ^ xs.length * (b - 1) := by omega
          _ = b ^ xs.length * b := hstep
          _ = b ^ (xs.length + 1) := (Nat.pow_succ b xs.length).symm
      rw [hlen, Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
      exact ⟨hge, hlt⟩

/-- Original `l2n_pow2_compute`: base `2 ^ p` digit lists as `MOD_2EXP` and
    `TIMES_2EXP`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "l2n_pow2_compute"]
theorem l2n_pow2_compute :
    (∀ p : Nat, holL2n (2 ^ p) [] = 0) ∧
      ∀ (p h : Nat) (t : List Nat), holL2n (2 ^ p) (h :: t) =
        holMod2exp p h + holTimes2exp p (holL2n (2 ^ p) t) := by
  constructor
  · intro p
    rfl
  · intro p h t
    simp only [holL2n, holMod2exp, holTimes2exp]
    rw [Nat.mul_comm (holL2n (2 ^ p) t)]

/-- Original `n2l_pow2_compute`: base `2 ^ p` digit lists split by
    `DIVMOD_2EXP`. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "n2l_pow2_compute"]
theorem n2l_pow2_compute (p n : Nat) (hp : 0 < p) :
    holN2l (2 ^ p) n =
      let (q, r) := holDivmod2exp p n
      if q = 0 then [r] else r :: holN2l (2 ^ p) q := by
  have hb2 : 2 ≤ 2 ^ p := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hp
  have hbfalse : ¬ (2 ^ p < 2) := by omega
  have hdiv : n / 2 ^ p = 0 ↔ n < 2 ^ p := Nat.div_eq_zero_iff_lt (by omega)
  rw [holN2l]
  simp only [hbfalse, or_false]
  by_cases h : n < 2 ^ p
  · rw [ite_eq_left h]
    simp [holDivmod2exp, hdiv.mpr h]
  · rw [ite_eq_right h]
    have hq : n / 2 ^ p ≠ 0 := fun hq => h (hdiv.mp hq)
    simp [holDivmod2exp, hq]

/-- Original `BITWISE_EVAL`: `BITWISE` peels the low bit, shifting both
    numbers right. -/
@[hol "HOL/src/num/extra_theories/bitScript.sml" "BITWISE_EVAL"]
theorem BITWISE_EVAL (n : Nat) (op : Bool → Bool → Bool) (a b : Nat) :
    holNumBitwise (n + 1) op a b =
      2 * holNumBitwise n op (a / 2) (b / 2) + holSbit (op (a % 2 = 1) (b % 2 = 1)) 0 := by
  induction n generalizing a b with
  | zero => simp [holNumBitwise, holBit, Nat.testBit_zero]
  | succ n ih =>
    have hstep : holNumBitwise (n + 1 + 1) op a b =
        holNumBitwise (n + 1) op a b
          + holSbit (op (holBit (n + 1) a) (holBit (n + 1) b)) (n + 1) := rfl
    have hbit : holBit (n + 1) a = holBit n (a / 2) := by
      simp only [holBit, Nat.testBit_succ]
    have hbit2 : holBit (n + 1) b = holBit n (b / 2) := by
      simp only [holBit, Nat.testBit_succ]
    have hunfold : holNumBitwise (n + 1) op (a / 2) (b / 2) =
        holNumBitwise n op (a / 2) (b / 2)
          + holSbit (op (holBit n (a / 2)) (holBit n (b / 2))) n := rfl
    have hsbit : holSbit (op (holBit n (a / 2)) (holBit n (b / 2))) (n + 1) =
        2 * holSbit (op (holBit n (a / 2)) (holBit n (b / 2))) n := by
      cases op (holBit n (a / 2)) (holBit n (b / 2)) with
      | true =>
        simp [holSbit, Nat.pow_succ]
        omega
      | false => simp [holSbit]
    rw [hstep, hbit, hbit2, ih a b, hunfold, hsbit]
    omega

/-- Original `BITWISE_l2n_2`: bitwise combination of two base-2 digit lists of
    equal length.  The proof is about 3.5x the 10-line HOL proof because HOL's
    `Induct`/`simp` automation collapses the list cases, the division and modulo
    facts and the final Boolean case; every Lean step is a faithful explicit
    split of those same cases. -/
@[hol "HOL/src/list/src/numposrepScript.sml" "BITWISE_l2n_2"]
theorem BITWISE_l2n_2 (l1 l2 : List Nat) (op : Bool → Bool → Bool)
    (h : l1.length = l2.length) :
    holNumBitwise l1.length op (holL2n 2 l1) (holL2n 2 l2) =
      holL2n 2 (l1.zipWith (fun x y => if op (x % 2 = 1) (y % 2 = 1) then 1 else 0) l2) := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with
    | nil => simp [holNumBitwise, holL2n]
    | cons y ys => simp at h
  | cons x xs ih =>
    cases l2 with
    | nil => simp at h
    | cons y ys =>
      have hlen : xs.length = ys.length := by
        simp only [List.length_cons] at h
        omega
      have hih := ih ys hlen
      have ha : (x % 2 + 2 * holL2n 2 xs) / 2 = holL2n 2 xs := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2),
          Nat.div_eq_of_lt (Nat.mod_lt x (by decide : 0 < 2)), Nat.zero_add]
      have hb : (y % 2 + 2 * holL2n 2 ys) / 2 = holL2n 2 ys := by
        rw [Nat.add_mul_div_left _ _ (by decide : 0 < 2),
          Nat.div_eq_of_lt (Nat.mod_lt y (by decide : 0 < 2)), Nat.zero_add]
      have hmod : (x % 2 + 2 * holL2n 2 xs) % 2 = x % 2 := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_mod x 2
      have hmod2 : (y % 2 + 2 * holL2n 2 ys) % 2 = y % 2 := by
        rw [Nat.add_mul_mod_self_left]
        exact Nat.mod_mod y 2
      simp only [List.length_cons, List.zipWith_cons_cons, holL2n]
      rw [BITWISE_EVAL xs.length op (x % 2 + 2 * holL2n 2 xs)
        (y % 2 + 2 * holL2n 2 ys), ha, hb, hmod, hmod2, hih]
      cases hc : op (decide (x % 2 = 1)) (decide (y % 2 = 1)) with
      | true =>
        have h1 : holSbit true 0 = 1 := by simp [holSbit]
        have h2 : (if true then (1 : Nat) else 0) % 2 = 1 := by decide
        rw [h1, h2]
        omega
      | false =>
        have h1 : holSbit false 0 = 0 := by simp [holSbit]
        have h2 : (if false then (1 : Nat) else 0) % 2 = 0 := by decide
        rw [h1, h2]
        omega

/-- Private helper for `n2l_DIV_MOD`: the base-`b` digit list of
    `q * b ^ k + r` is the low `k` digits of `r` zero-padded to `k` places
    followed by the digits of `q`, for a nonzero high part `q` and `r < b ^ k`. -/
private theorem holN2l_mul_pow_add (b : Nat) (hb : 1 < b) :
    ∀ k q r : Nat, 1 ≤ k → 1 ≤ q → r < b ^ k →
      holN2l b (q * b ^ k + r)
        = holN2l b r ++ List.replicate (k - (holN2l b r).length) 0 ++ holN2l b q := by
  intro k
  induction k with
  | zero =>
    intro q r hk _
    omega
  | succ k ih =>
    intro q r _ hq hr
    have hbpos : 0 < b := by omega
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · subst hk0
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] at hr ⊢
      have hlow : holN2l b r = [r] := by
        rw [holN2l, ite_eq_left (Or.inl hr), Nat.mod_eq_of_lt hr]
      have hmod : (q * b + r) % b = r := by
        rw [Nat.add_comm (q * b) r, Nat.mul_comm q b, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hr]
      have hdiv : (q * b + r) / b = q := by
        rw [Nat.add_comm (q * b) r, Nat.mul_comm q b, Nat.add_mul_div_left _ _ hbpos,
          Nat.div_eq_of_lt hr]
        simp
      have hge : ¬ (q * b + r < b) := by
        have h1 : b ≤ q * b := by
          calc b = 1 * b := (Nat.one_mul b).symm
            _ ≤ q * b := Nat.mul_le_mul_right b hq
        omega
      have hunfold : holN2l b (q * b + r)
          = (q * b + r) % b :: holN2l b ((q * b + r) / b) := by
        rw [holN2l, ite_eq_right (by omega)]
      rw [hunfold, hmod, hdiv, hlow]
      simp
    · have hpow : b ^ k.succ = b ^ k * b := Nat.pow_succ b k
      have hr0 : r % b < b := Nat.mod_lt r hbpos
      have hr1 : r / b < b ^ k := by
        have hlt : r < b * b ^ k := by
          rw [Nat.mul_comm b (b ^ k), ← hpow]
          exact hr
        exact Nat.div_lt_of_lt_mul hlt
      have hrdec : r = b * (r / b) + r % b := by
        rw [Nat.mul_comm b (r / b)]
        exact (Nat.div_add_mod' r b).symm
      have hdec : q * b ^ k.succ + r = b * (q * b ^ k + r / b) + r % b := by
        calc q * b ^ k.succ + r
            = q * (b ^ k * b) + (b * (r / b) + r % b) := by
              conv_lhs => rw [hpow, hrdec]
          _ = b * (q * b ^ k) + (b * (r / b) + r % b) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (q * b ^ k) b]
          _ = b * (q * b ^ k + r / b) + r % b := by
              rw [Nat.mul_add, Nat.add_assoc]
      have hmod : (q * b ^ k.succ + r) % b = r % b := by
        rw [hdec, Nat.add_comm (b * (q * b ^ k + r / b)) (r % b),
          Nat.add_mul_mod_self_left, Nat.mod_mod]
      have hdiv : (q * b ^ k.succ + r) / b = q * b ^ k + r / b := by
        rw [hdec, Nat.add_comm (b * (q * b ^ k + r / b)) (r % b),
          Nat.add_mul_div_left _ _ hbpos, Nat.div_eq_of_lt hr0]
        simp
      have hge : ¬ (q * b ^ k.succ + r < b) := by
        have hpowge : b ≤ b ^ k.succ := by
          calc b = b ^ 1 := (Nat.pow_one b).symm
            _ ≤ b ^ k.succ := Nat.pow_le_pow_right hbpos (by omega)
        have h1 := Nat.mul_le_mul hq hpowge
        simp only [Nat.one_mul] at h1
        omega
      have hunfold : holN2l b (q * b ^ k.succ + r)
          = (q * b ^ k.succ + r) % b :: holN2l b ((q * b ^ k.succ + r) / b) := by
        rw [holN2l, ite_eq_right (by omega)]
      have hih := ih q (r / b) hkpos hq hr1
      rw [hunfold, hmod, hdiv, hih]
      by_cases hrlt : r < b
      · have hzero : r / b = 0 := Nat.div_eq_of_lt hrlt
        have hlow : holN2l b r = [r] := by
          rw [holN2l, ite_eq_left (Or.inl hrlt), Nat.mod_eq_of_lt hrlt]
        have hn0 : holN2l b 0 = [0] := by
          rw [holN2l, ite_eq_left (Or.inl hbpos), Nat.zero_mod]
        have hrep : [0] ++ List.replicate (k - 1) 0 = List.replicate k 0 := by
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1, List.replicate_succ]
          rfl
        rw [hlow, hzero, hn0, Nat.mod_eq_of_lt hrlt]
        simp [hrep]
      · have hunfold2 : holN2l b r = r % b :: holN2l b (r / b) := by
          rw [holN2l, ite_eq_right (by omega)]
        have hsub : k + 1 - ((holN2l b (r / b)).length + 1)
            = k - (holN2l b (r / b)).length := by
          omega
        rw [hunfold2, List.length_cons, hsub]
        simp

/-- Original `n2l_DIV_MOD`: splitting a base-`b` numeral at `b ^ k` gives the
    low `k` digits (zero-padded) followed by the digits of the high part. -/
@[hol "cakeml/misc/miscScript.sml" "n2l_DIV_MOD"]
theorem n2l_DIV_MOD (b n k : Nat) (h : 1 < b ∧ 0 < k ∧ b ^ k ≤ n) :
    holN2l b (n % b ^ k) ++ List.replicate (k - (holN2l b (n % b ^ k)).length) 0
      ++ holN2l b (n / b ^ k) = holN2l b n := by
  obtain ⟨hb, hk, hbn⟩ := h
  have hbpos : 0 < b := by omega
  have hpowpos : 0 < b ^ k := by
    rw [Nat.pow_pos_iff]
    exact Or.inl hbpos
  have hq : 1 ≤ n / b ^ k := by
    have hle := Nat.div_le_div_right (c := b ^ k) hbn
    rwa [Nat.div_self hpowpos] at hle
  have hsplit : n = n / b ^ k * b ^ k + n % b ^ k := (Nat.div_add_mod' n (b ^ k)).symm
  conv_rhs => rw [hsplit]
  exact (holN2l_mul_pow_add b hb k (n / b ^ k) (n % b ^ k) hk hq
    (Nat.mod_lt n hpowpos)).symm

end Flapjack
