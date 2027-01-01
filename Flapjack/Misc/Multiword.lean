module

public import Flapjack.HolRef
public import Flapjack.Misc.ListEl

@[expose] public section

/-! Multiword integer encodings from the HOL multiword library. -/
namespace Flapjack.Misc.Multiword

/-- Natural number represented as little-endian word digits. The production
constant compiler uses it through `i2mw`. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "n2mw_def"
  (words_as_type_indexed_bitvec)]
def n2mw {width : Nat} [NeZero width] (n : Nat) : List (BitVec width) :=
  if n = 0 then [] else
    BitVec.ofNat width (n % 2 ^ width) :: n2mw (n / 2 ^ width)
termination_by n
decreasing_by
  apply Nat.div_lt_self (by omega)
  exact Nat.one_lt_two_pow (NeZero.ne width)

/-- Signed integer represented by its sign and magnitude words. The production
constant compiler uses this definition directly. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "i2mw_def"
  (words_as_type_indexed_bitvec)]
def i2mw {width : Nat} [NeZero width] (i : Int) : Bool × List (BitVec width) :=
  (decide (i < 0), n2mw i.natAbs)

/-- Interpret little-endian word digits as a natural number. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw2n_def"
  (words_as_type_indexed_bitvec)]
def mw2n {width : Nat} [NeZero width] : List (BitVec width) → Nat
  | [] => 0
  | x :: xs => x.toNat + 2 ^ width * mw2n xs

/-- Compare word lists from the most significant end, preserving HOL's
unspecified `LAST []` when the second list is shorter. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw_cmp_def"
  (words_as_type_indexed_bitvec)]
noncomputable def mwCmp {width : Nat} [NeZero width] (xs ys : List (BitVec width)) : Option Bool :=
  if xs = [] then none
  else if holLast xs = holLast ys then mwCmp xs.dropLast ys.dropLast
  else some (decide (holLast xs < holLast ys))
termination_by xs.length
decreasing_by
  simp only [List.length_dropLast]
  cases xs <;> simp_all

/-- Decode a sign-and-magnitude representation as a signed integer. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw2i_def"
  (words_as_type_indexed_bitvec)]
def mw2i {width : Nat} [NeZero width] : Bool × List (BitVec width) → Int
  | (false, xs) => Int.ofNat (mw2n xs)
  | (true, xs) => -Int.ofNat (mw2n xs)

/-- Converting a natural to words and back preserves its value. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw2n_n2mw"
  (words_as_type_indexed_bitvec)]
theorem mw2n_n2mw {width : Nat} [NeZero width] (n : Nat) : mw2n (n2mw n : List (BitVec width)) = n := by
  rw [n2mw]
  split
  · simp_all [mw2n]
  · simp only [mw2n, BitVec.toNat_ofNat, Nat.mod_mod]
    rw [mw2n_n2mw (n / 2 ^ width)]
    exact Nat.mod_add_div n (2 ^ width)
termination_by n
decreasing_by
  apply Nat.div_lt_self (by omega)
  exact Nat.one_lt_two_pow (NeZero.ne width)

/-- Converting an integer to signed words and back preserves its value. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw2i_i2mw"
  (words_as_type_indexed_bitvec)]
theorem mw2i_i2mw {width : Nat} [NeZero width] (i : Int) : mw2i (i2mw i : Bool × List (BitVec width)) = i := by
  cases i with
  | ofNat n =>
    have nonnegative : ¬ (Int.ofNat n < 0) := by
      rw [Int.ofNat_eq_natCast]
      exact Int.not_lt_of_ge (Int.natCast_nonneg n)
    change mw2i (decide (Int.ofNat n < 0), n2mw (Int.ofNat n).natAbs) = Int.ofNat n
    rw [show decide (Int.ofNat n < 0) = false from decide_eq_false nonnegative]
    simp [mw2i, mw2n_n2mw]
  | negSucc n =>
    change mw2i (decide (Int.negSucc n < 0), n2mw (Int.negSucc n).natAbs) = Int.negSucc n
    simp only [Int.negSucc_lt_zero, decide_true, Int.natAbs_negSucc, mw2i, mw2n_n2mw]
    rw [Int.negSucc_eq]
    simp

/-- HOL `mw_ok_def` (`multiwordScript.sml`): a nonempty word list is
well-formed when its last word is nonzero. HOL's Boolean implication is stated
as a proposition; `LAST` uses the reviewed total `holLast` rendering. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw_ok_def"
  (words_as_type_indexed_bitvec)]
noncomputable def mwOk {width : Nat} [NeZero width] (xs : List (BitVec width)) : Prop :=
  xs ≠ [] → holLast xs ≠ 0

/-- HOL `mw_ok_n2mw` (`multiwordScript.sml`): every little-endian encoding
`n2mw n` is a well-formed word list.
Length note: HOL is 15 lines (262-276). Lean is 41 lines (about 2.7x,
disclosed over 2x). -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "mw_ok_n2mw"
  (words_as_type_indexed_bitvec)]
theorem mwOk_n2mw {width : Nat} [NeZero width] (n : Nat) :
    mwOk (n2mw n : List (BitVec width)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold mwOk
      rw [n2mw]
      split
      · rename_i hn
        intro hne
        exact absurd rfl hne
      · rename_i hn
        intro _
        rw [holLast_cons]
        by_cases ht : n2mw (width := width) (n / 2 ^ width) = []
        · rw [ite_eq_left ht]
          have hdiv : n / 2 ^ width = 0 := by
            by_cases hd : n / 2 ^ width = 0
            · exact hd
            · rw [n2mw] at ht
              simp [hd] at ht
          have hlt : n < 2 ^ width := by
            by_cases hlt : n < 2 ^ width
            · exact hlt
            · have hle : 2 ^ width ≤ n := Nat.le_of_not_lt hlt
              have hpos : 0 < n / 2 ^ width := Nat.div_pos hle (Nat.two_pow_pos width)
              omega
          intro hzero
          have hzero' : (BitVec.ofNat width (n % 2 ^ width)).toNat = 0 := by
            rw [hzero]
            simp
          rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (Nat.mod_lt n (Nat.two_pow_pos width)),
            Nat.mod_eq_of_lt hlt] at hzero'
          have hnpos : 0 < n := Nat.pos_of_ne_zero hn
          omega
        · rw [ite_eq_right ht]
          have hlt := Nat.div_lt_self (Nat.pos_of_ne_zero hn)
            (Nat.one_lt_two_pow (NeZero.ne width))
          have ih' := ih (n / 2 ^ width) hlt
          unfold mwOk at ih'
          exact ih' ht

/-- HOL's boolean-to-natural embedding. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "b2n_def"]
def b2n : Bool → Nat
  | true => 1
  | false => 0

/-- HOL's boolean-to-word embedding: the natural value as a word. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "b2w_def"
  (words_as_type_indexed_bitvec)]
def b2w {width : Nat} [NeZero width] (c : Bool) : BitVec width :=
  BitVec.ofNat width (b2n c)

/-- Single-word addition with carry: the wrapped sum and the carry-out flag. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "single_add_def"
  (words_as_type_indexed_bitvec)]
def singleAdd {width : Nat} [NeZero width] (x y : BitVec width) (c : Bool) :
    BitVec width × Bool :=
  (x + y + b2w c, decide (2 ^ width ≤ x.toNat + y.toNat + b2n c))

/-- Single-word subtraction with borrow, as complemented addition. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "single_sub_def"
  (words_as_type_indexed_bitvec)]
def singleSub {width : Nat} [NeZero width] (x y : BitVec width) (c : Bool) :
    BitVec width × Bool :=
  singleAdd x (~~~y) c

/-- Single-word multiplication with carry-in: the low word and the high word. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "single_mul_def"
  (words_as_type_indexed_bitvec)]
def singleMul {width : Nat} [NeZero width] (x y c : BitVec width) :
    BitVec width × BitVec width :=
  (x * y + c, BitVec.ofNat width ((x.toNat * y.toNat + c.toNat) / 2 ^ width))

/-- Single-word division of the two-word dividend `x1 x2` by `y`: quotient and
remainder, with HOL's total division by zero. -/
@[hol "HOL/examples/machine-code/multiword/multiwordScript.sml" "single_div_def"
  (words_as_type_indexed_bitvec)]
def singleDiv {width : Nat} [NeZero width] (x1 x2 y : BitVec width) :
    BitVec width × BitVec width :=
  (BitVec.ofNat width ((x1.toNat * 2 ^ width + x2.toNat) / y.toNat),
    BitVec.ofNat width ((x1.toNat * 2 ^ width + x2.toNat) % y.toNat))

end Flapjack.Misc.Multiword
