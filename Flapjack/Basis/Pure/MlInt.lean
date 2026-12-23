module

public import Flapjack.Basis.Pure.MlString
public import Flapjack.Basis.Pure.MlString.Length
public import Flapjack.Basis.Pure.MlString.Ops
public import Flapjack.Misc.ASCIInumbers
public import Flapjack.Misc.NumToHexString

@[expose] public section

/-!
# Cake `mlint` integer/string conversions

Counterparts of `cakeml/basis/pure/mlintScript.sml`: decimal rendering of
integers (`toChar`, `num_to_chars`, `int_to_string`, `toString`, `num_to_str`)
and the parsers (`fromChar`, `fromChars_range`, `fromChars`, `fromString`,
`fromNatString`), plus `int_cmp` and the gcd helpers.

`mlstring` is the reviewed `MlString` carrier (`implode`/`explode`), `strlen`,
`strsub` and `substring` are the reviewed `mlstringScript` ports, and
`num_to_dec_string`/`HEX` are the reviewed `ASCIInumbers` ports.  HOL's `CHR`
and `ORD` are the untagged `holChr`/`holOrd` pair of
`Flapjack/Compiler/Backend/Serialiser/NumListEncDec.lean` (`BitVec.ofNat 8`
and `BitVec.toNat`); they are written out here so this basis module does not
import a compiler module.

HOL's `num_to_chars` and the two `fromChars` recursions use custom
well-founded measures.  The Lean equations keep HOL's clauses; only the
termination measure and its proof are Lean-side (they are not observable
through the equation lemmas).
-/

namespace Flapjack.Basis.Pure.MlInt

open Flapjack.Basis.Pure.MlString
open Flapjack.Basis.Pure.MlString.MlString

/-- Original `toChar_def`: a decimal/hex digit as a character. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "toChar_def"]
def toChar (digit : Nat) : HolChar :=
  if digit < 10 then BitVec.ofNat 8 (48 + digit) else BitVec.ofNat 8 (65 + digit - 10)

/-- Original `toChar_HEX`: below 16 the digit rendering is the reviewed `HEX`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "toChar_HEX"]
theorem toChar_HEX (d : Nat) (h : d < 16) : toChar d = holHex d := by
  unfold toChar holHex
  by_cases hd : d < 10
  · rw [ite_eq_left hd, ite_eq_left hd]
  · rw [ite_eq_right hd, ite_eq_right hd, ite_eq_left h]
    congr 1
    omega

/-- Original `add_lt_divisible_iff` (source-local): a divisible addend keeps
    the sum below `n` exactly when both the summand and the addend are. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "add_lt_divisible_iff"]
theorem add_lt_divisible_iff (y n x : Nat) (h : y % n = 0) :
    x + y < n ↔ x < n ∧ y = 0 := by
  constructor
  · intro hlt
    have hy : y = 0 := by
      by_contra hyne
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with hn0 | hnpos
        · rw [hn0, Nat.mod_zero] at h
          omega
        · exact hnpos
      have hle : n ≤ y :=
        Nat.le_of_dvd (Nat.pos_of_ne_zero hyne) (Nat.dvd_iff_mod_eq_zero.mpr h)
      omega
    omega
  · rintro ⟨hx, rfl⟩
    simpa using hx

/-- Original `ORD_HEX_BOUND1` (source-local): a decimal digit's code is at
    least the code of `0`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "ORD_HEX_BOUND1"]
theorem ORD_HEX_BOUND1 (i : Nat) (h : i < 10) : 48 ≤ (holHex i).toNat := by
  unfold holHex
  rw [ite_eq_left h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Original `ORD_HEX_BOUND2` (source-local): a decimal digit's code is at
    most the code of `9`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "ORD_HEX_BOUND2"]
theorem ORD_HEX_BOUND2 (i : Nat) (h : i < 10) : (holHex i).toNat ≤ 57 := by
  unfold holHex
  rw [ite_eq_left h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- Original `exp_for_dec_enc_def`: the decimal chunk exponent. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "exp_for_dec_enc_def"]
def expForDecEnc : Nat := 8

/-- Original `padLen_DEC_def`: the decimal chunk width. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "padLen_DEC_def"]
def padLenDEC : Nat := expForDecEnc

/-- Original `maxSmall_DEC_def1`: the largest value in one decimal chunk. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "maxSmall_DEC_def1"]
def maxSmallDEC : Nat := 10 ^ expForDecEnc

/-- Original `num_to_chars_def`: the decimal digits of `i`, least significant
    first, in chunks of `exp_for_dec_enc` digits.  HOL splices the evaluated
    `10 ** exp_for_dec_enc` as the literal `100000000` in its first clause; the
    Lean clause keeps the same literal. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_chars_def"]
def numToChars : Nat → Nat → Nat → List HolChar → List HolChar
  | i, 0, k, acc => numToChars (i / 100000000) expForDecEnc ((i % 100000000) + k) acc
  | i, j + 1, k, acc =>
    if k < 10 ∧ i = 0 then toChar k :: acc
    else numToChars i j (k / 10) (toChar (k % 10) :: acc)
termination_by i j k _ => i * 10 ^ j + k + (expForDecEnc - j)
decreasing_by
  · simp only [expForDecEnc, Nat.pow_zero, Nat.mul_one]
    have := Nat.div_add_mod i 100000000
    omega
  · simp only [expForDecEnc]
    rw [Nat.pow_succ]
    set m := i * 10 ^ j with hm
    have hmul : i * (10 ^ j * 10) = m * 10 := by
      rw [hm, Nat.mul_assoc]
    rw [hmul]
    by_cases hi : i = 0
    · have hk : ¬ k < 10 := by
        intro hk
        exact ‹¬(k < 10 ∧ i = 0)› ⟨hk, hi⟩
      omega
    · have hm1 : 0 < m := by
        rw [hm]
        exact Nat.mul_pos (by omega) (Nat.pow_pos (by decide : 0 < 10))
      simp only [Nat.succ_eq_add_one]
      omega

/-- Original `int_to_string_def`: decimal rendering with a caller-chosen sign
    character. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "int_to_string_def"]
def intToString (negChar : HolChar) (i : Int) : MlString :=
  if 0 ≤ i then .implode (numToChars i.toNat 0 0 [])
  else .implode (negChar :: numToChars i.natAbs 0 0 [])

/-- Original `toString_def1`: integer rendering with the CakeML `~` sign. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "toString_def1"]
def holToString (i : Int) : MlString := intToString (BitVec.ofNat 8 126) i

/-- Original `num_to_str_def`: decimal rendering of a natural number. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_def"]
def numToStr (n : Nat) : MlString := holToString (Int.ofNat n)

/-- Original `fromChar_unsafe_def`: the unchecked digit value of a character. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChar_unsafe_def"]
def fromCharUnsafe (c : HolChar) : Nat := c.toNat - 48

/-- Original `fromChar_def`: the checked digit value of a character. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChar_def"]
def fromChar (c : HolChar) : Option Nat :=
  match c.toNat with
  | 48 => some 0
  | 49 => some 1
  | 50 => some 2
  | 51 => some 3
  | 52 => some 4
  | 53 => some 5
  | 54 => some 6
  | 55 => some 7
  | 56 => some 8
  | 57 => some 9
  | _ => none

/-- Original `fromChar_IS_SOME_IFF`: the checked parser succeeds exactly on
    decimal digits. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChar_IS_SOME_IFF"]
theorem fromChar_IS_SOME_IFF (c : HolChar) :
    (fromChar c).isSome = true ↔ holIsDigit c = true := by
  unfold fromChar holIsDigit
  split
  all_goals simp_all
  omega

/-- Original `fromChar_eq_unsafe`: on a decimal digit the checked parser agrees
    with the unchecked one. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChar_eq_unsafe"]
theorem fromChar_eq_unsafe (c : HolChar) (h : holIsDigit c = true) :
    fromChar c = some (fromCharUnsafe c) := by
  have hd : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simpa [holIsDigit, Bool.and_eq_true] using h
  obtain ⟨lo, hi⟩ := hd
  unfold fromChar fromCharUnsafe
  split
  all_goals simp_all
  omega

/-- Original `fromChar_unsafe_thm`: the unchecked digit value of a decimal
    digit character is its one-character decimal decode. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChar_unsafe_thm"]
theorem fromChar_unsafe_thm (h : HolChar) (hdigit : holIsDigit h = true) :
    fromCharUnsafe h = holNumFromDecString [h] := by
  have hd : 48 ≤ h.toNat ∧ h.toNat ≤ 57 := by
    simpa [holIsDigit, Bool.and_eq_true] using hdigit
  obtain ⟨lo, hi⟩ := hd
  have hunhex : holUnhex h = h.toNat - 48 := by
    unfold holUnhex
    rw [ite_eq_left ⟨lo, hi⟩]
  unfold fromCharUnsafe holNumFromDecString holS2n
  simp only [List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    holL2n]
  rw [Nat.mod_eq_of_lt (by omega)]
  simp
  exact hunhex.symm

/-- Original `fromChars_range_unsafe_def`: parse `n` unchecked digits starting
    at offset `l`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_unsafe_def"]
noncomputable def fromCharsRangeUnsafe (l : Nat) : Nat → MlString → Nat
  | 0, _ => 0
  | n + 1, str => fromCharsRangeUnsafe l n str * 10 + fromCharUnsafe (strsub str (l + n))

/-- Original `fromChars_range_def`: parse `n` checked digits starting at
    offset `l`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_def"]
noncomputable def fromCharsRange (l : Nat) : Nat → MlString → Option Nat
  | 0, _ => some 0
  | n + 1, str =>
    let rest := (fromCharsRange l n str).map (· * 10)
    let head := fromChar (strsub str (l + n))
    match rest, head with
    | some a, some b => some (a + b)
    | _, _ => none

/-- Original `fromChars_range_unsafe_0_substring_thm`: parsing from the front
    of a string only inspects a prefix of it. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_unsafe_0_substring_thm"]
theorem fromChars_range_unsafe_0_substring_thm (m r : Nat) (s : MlString) (h : r ≤ m) :
    fromCharsRangeUnsafe 0 r s = fromCharsRangeUnsafe 0 r (substring s 0 m) := by
  induction r with
  | zero => rw [fromCharsRangeUnsafe, fromCharsRangeUnsafe]
  | succ r ih =>
    rw [fromCharsRangeUnsafe, fromCharsRangeUnsafe]
    simp only [Nat.zero_add]
    have hr : r < m := by omega
    rw [ih (by omega), strsub_substring_zero r m s hr]

/-- Original `fromChars_range_eq_unsafe`: on decimal digits the checked range
    parser agrees with the unchecked one. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_eq_unsafe"]
theorem fromChars_range_eq_unsafe (str : List HolChar) (l r : Nat)
    (h : str.all holIsDigit = true ∧ l + r ≤ str.length) :
    fromCharsRange l r (.implode str) = some (fromCharsRangeUnsafe l r (.implode str)) := by
  obtain ⟨hall, _⟩ := h
  induction r with
  | zero => rw [fromCharsRange, fromCharsRangeUnsafe]
  | succ r ih =>
    have hprev : l + r ≤ str.length := by omega
    have hidx : l + r < str.length := by omega
    have hdigit : holIsDigit str[l + r] = true :=
      List.all_eq_true.mp hall _ (List.getElem_mem hidx)
    have hstrsub : strsub (.implode str) (l + r) = str[l + r] := by
      rw [strsub, MlString.explode_implode]
      exact holEl_eq_getElem (l + r) str hidx
    rw [fromCharsRange, fromCharsRangeUnsafe]
    rw [ih hprev, hstrsub, fromChar_eq_unsafe _ hdigit]
    rfl

/-- Original `fromChars_unsafe_def`: parse `n` unchecked digits, chunked by
    `padLen_DEC`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_unsafe_def"]
noncomputable def fromCharsUnsafe : Nat → MlString → Nat
  | 0, _ => 0
  | n + 1, str =>
    if n + 1 ≤ padLenDEC then fromCharsRangeUnsafe 0 (n + 1) str
    else
      let n' := (n + 1) - padLenDEC
      let front := fromCharsUnsafe n' str * maxSmallDEC
      let back := fromCharsRangeUnsafe n' padLenDEC str
      front + back
termination_by n _ => n
decreasing_by
  simp only [padLenDEC, expForDecEnc]
  omega

/-- Original `fromChars_def`: parse `n` checked digits, chunked by
    `padLen_DEC`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_def"]
noncomputable def fromChars : Nat → MlString → Option Nat
  | 0, _ => none
  | n + 1, str =>
    if n + 1 ≤ padLenDEC then fromCharsRange 0 (n + 1) str
    else
      let n' := (n + 1) - padLenDEC
      let front := (fromChars n' str).map (· * maxSmallDEC)
      let back := fromCharsRange n' padLenDEC str
      match front, back with
      | some a, some b => some (a + b)
      | _, _ => none
termination_by n _ => n
decreasing_by
  simp only [padLenDEC, expForDecEnc]
  omega

/-- Original `fromChars_eq_unsafe`: the checked parser agrees with the
    unchecked one on digit-only strings of sufficient length. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_eq_unsafe"]
theorem fromChars_eq_unsafe (n : Nat) (str : List HolChar)
    (h : str.all holIsDigit = true ∧ n ≤ str.length ∧ 1 ≤ n) :
    fromChars n (.implode str) = some (fromCharsUnsafe n (.implode str)) := by
  obtain ⟨hall, hlen, hpos⟩ := h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => omega
    | k + 1 =>
      have hpadpos : 0 < padLenDEC := by
        unfold padLenDEC
        decide
      by_cases hle : k + 1 ≤ padLenDEC
      · rw [fromChars, fromCharsUnsafe, ite_eq_left hle, ite_eq_left hle]
        rw [fromChars_range_eq_unsafe]
        exact ⟨hall, by simpa using hlen⟩
      · have hpadle : padLenDEC ≤ k + 1 := Nat.le_of_lt (Nat.lt_of_not_le hle)
        have hn'len : (k + 1) - padLenDEC ≤ str.length :=
          Nat.le_trans (Nat.sub_le _ _) hlen
        have hn'lt : (k + 1) - padLenDEC < k + 1 := Nat.sub_lt (by omega) hpadpos
        have hn'pos : 1 ≤ (k + 1) - padLenDEC :=
          Nat.succ_le_of_lt (Nat.sub_pos_of_lt (Nat.lt_of_not_le hle))
        rw [fromChars, fromCharsUnsafe, ite_eq_right hle, ite_eq_right hle]
        dsimp only
        rw [ih _ hn'lt hn'len hn'pos]
        rw [fromChars_range_eq_unsafe _ _ _
          ⟨hall, by
            rw [Nat.sub_add_cancel hpadle]
            exact hlen⟩]
        simp

/-- Original `fromString_unsafe_def`: unchecked integer parsing. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_unsafe_def"]
noncomputable def fromStringUnsafe (str : MlString) : Int :=
  if strlen str = 0 then 0
  else if strsub str 0 = BitVec.ofNat 8 126 then
    -(Int.ofNat (fromCharsUnsafe (strlen str - 1) (substring str 1 (strlen str - 1))))
  else Int.ofNat (fromCharsUnsafe (strlen str) str)

/-- Original `fromString_def`: checked integer parsing with `~`, `-` and `+`
    sign characters. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_def"]
noncomputable def fromString (str : MlString) : Option Int :=
  if strlen str = 0 then none
  else if strsub str 0 = BitVec.ofNat 8 126 ∨ strsub str 0 = BitVec.ofNat 8 45 then
    (fromChars (strlen str - 1) (substring str 1 (strlen str - 1))).map
      (fun n => -(Int.ofNat n))
  else if strsub str 0 = BitVec.ofNat 8 43 then
    (fromChars (strlen str - 1) (substring str 1 (strlen str - 1))).map Int.ofNat
  else (fromChars (strlen str) str).map Int.ofNat

/-- Original `fromNatString_def`: integer parsing restricted to naturals. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromNatString_def"]
noncomputable def fromNatString (str : MlString) : Option Nat :=
  match fromString str with
  | none => none
  | some i => if 0 ≤ i then some i.toNat else none

/-- Original `int_cmp_def`: integer comparison, avoiding `=` for speed. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "int_cmp_def"]
def intCmp (i j : Int) : Ordering :=
  if i < j then Ordering.lt else if j < i then Ordering.gt else Ordering.eq

/-- Original `num_gcd_def`: Euclid's algorithm on naturals. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_gcd_def"]
def numGcd : Nat → Nat → Nat
  | a, b => if a = 0 then b else numGcd (b % a) a
termination_by a _ => a
decreasing_by
  have h : 0 < a := by omega
  exact Nat.mod_lt _ h

/-- Original `num_gcd_eq_gcd`: Euclid's algorithm is Lean's `Nat.gcd`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_gcd_eq_gcd"]
theorem num_gcd_eq_gcd : numGcd = Nat.gcd := by
  funext a b
  induction a, b using numGcd.induct with
  | case1 b => simp [numGcd, Nat.gcd_zero_left]
  | case2 a b ha ih =>
    rw [numGcd, ite_eq_right ha, Nat.gcd_rec]
    exact ih

/-- Original `int_gcd_def`: gcd on the absolute values of two integers. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "int_gcd_def"]
def intGcd (m n : Int) : Int := Int.ofNat (numGcd m.natAbs n.natAbs)

private theorem dec_append (m d : Nat) (hm : m ≠ 0) (hd : d < 10) :
    holNumToDecString (10 * m + d) = holNumToDecString m ++ [toChar d] := by
  have h1 : holNumToDecString (10 * m + d) = ((holN2l 10 (10 * m + d)).map holHex).reverse := rfl
  have h2 : holNumToDecString m = ((holN2l 10 m).map holHex).reverse := rfl
  rw [h1, h2]
  have hnot : ¬ (10 * m + d < 10 ∨ 10 < 2) := by omega
  have hmod : (10 * m + d) % 10 = d := by
    rw [Nat.add_comm (10 * m) d, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd]
  have hdiv : (10 * m + d) / 10 = m := by
    rw [Nat.add_comm (10 * m) d, Nat.add_mul_div_left _ _ (by decide : 0 < 10),
      Nat.div_eq_of_lt hd, Nat.zero_add]
  conv_lhs => rw [holN2l]
  rw [ite_eq_right hnot, hmod, hdiv, List.map_cons, List.reverse_cons, ← toChar_HEX d (by omega)]

private theorem dec_digit (k : Nat) (hk : k < 10) :
    holNumToDecString k = [toChar k] := by
  unfold holNumToDecString holN2s holN2l
  rw [ite_eq_left (Or.inl hk), Nat.mod_eq_of_lt hk]
  simp [toChar_HEX k (by omega)]

@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_chars_thm"]
theorem num_to_chars_thm (i j k : Nat) (acc : List HolChar) :
    numToChars i j k acc = holNumToDecString (k + i * 10 ^ j) ++ acc := by
  induction i, j, k, acc using numToChars.induct with
  | case1 i k acc ih =>
    rw [numToChars, ih]
    have hval : i % 100000000 + k + i / 100000000 * 10 ^ expForDecEnc = k + i := by
      rw [expForDecEnc]
      have h := Nat.div_add_mod i 100000000
      omega
    rw [hval, Nat.pow_zero, Nat.mul_one]
  | case2 i j k acc hcond =>
    obtain ⟨hk, hi⟩ := hcond
    rw [numToChars, ite_eq_left ⟨hk, hi⟩]
    have hk' : k + i * 10 ^ (j + 1) = k := by
      rw [hi, Nat.zero_mul, Nat.add_zero]
    rw [hk', dec_digit k hk]
    rfl
  | case3 i j k acc hnot ih =>
    set t := i * 10 ^ j with ht_def
    have hpow : i * 10 ^ (j + 1) = 10 * t := by
      rw [Nat.pow_succ, ht_def]
      rw [← Nat.mul_assoc, Nat.mul_comm (i * 10 ^ j) 10]
    rw [numToChars, ite_eq_right hnot, ih, hpow]
    have hstep : k + 10 * t = 10 * (k / 10 + t) + k % 10 := by
      have h := Nat.div_add_mod k 10
      rw [Nat.mul_add]
      omega
    rw [hstep]
    have hm : k / 10 + t ≠ 0 := by
      intro ht0
      have h1 := hstep
      rw [ht0] at h1
      have hk : k < 10 := by
        have := Nat.mod_lt k (by decide : 0 < 10)
        omega
      have hi : t = 0 := by omega
      have hi0 : i = 0 := by
        rw [ht_def] at hi
        rcases Nat.mul_eq_zero.mp hi with h | h
        · exact h
        · exact absurd h (pow_ne_zero _ (by decide : (10 : Nat) ≠ 0))
      exact hnot ⟨hk, hi0⟩
    rw [dec_append _ _ hm (Nat.mod_lt _ (by decide : 0 < 10))]
    rw [List.append_assoc]
    rfl

@[hol "cakeml/basis/pure/mlintScript.sml" "int_to_string_thm"]
theorem int_to_string_thm (negChar : HolChar) (i : Int) :
    intToString negChar i =
      MlString.implode ((if i < 0 then [negChar] else []) ++ holNumToDecString i.natAbs) := by
  unfold intToString
  by_cases h : 0 ≤ i
  · rw [ite_eq_left h, ite_eq_right (by omega : ¬ i < 0)]
    have h1 : i.toNat = i.natAbs := by omega
    rw [h1, num_to_chars_thm]
    simp
  · rw [ite_eq_right h, ite_eq_left (by omega : i < 0)]
    rw [num_to_chars_thm]
    simp

@[hol "cakeml/basis/pure/mlintScript.sml" "toString_thm"]
theorem toString_thm (i : Int) :
    holToString i =
      MlString.implode
        ((if i < 0 then [BitVec.ofNat 8 126] else []) ++ holNumToDecString i.natAbs) := by
  unfold holToString
  exact int_to_string_thm (BitVec.ofNat 8 126) i

@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_thm"]
theorem num_to_str_thm (n : Nat) :
    numToStr n = MlString.implode (holNumToDecString n) := by
  unfold numToStr holToString
  rw [int_to_string_thm]
  simp

private theorem holN2l_ne_nil (b n : Nat) : holN2l b n ≠ [] := by
  rw [holN2l]
  split
  · simp
  · simp

/-- Original `num_to_str_not_nil`: the decimal rendering is never empty. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_not_nil"]
theorem num_to_str_not_nil (i : Nat) (s : List HolChar)
    (h : numToStr i = MlString.implode s) : s ≠ [] := by
  intro hs
  rw [hs] at h
  rw [num_to_str_thm] at h
  injection h with h
  have hne := holN2l_ne_nil 10 i
  unfold holNumToDecString holN2s at h
  simp at h
  exact hne h

private theorem holN2l_lt (b n d : Nat) (hb : 2 ≤ b) (hd : d ∈ holN2l b n) : d < b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [holN2l] at hd
    split at hd
    · simp at hd
      subst hd
      exact Nat.mod_lt _ (by omega)
    · simp at hd
      rcases hd with rfl | hd
      · exact Nat.mod_lt _ (by omega)
      · exact ih _ (Nat.div_lt_self (by omega) (by omega)) hd

private theorem holIsDigit_holHex (d : Nat) (hd : d < 10) :
    holIsDigit (holHex d) = true := by
  have h1 : holHex d = BitVec.ofNat 8 (48 + d) := by
    unfold holHex
    rw [ite_eq_left hd]
  rw [h1, holIsDigit, Bool.and_eq_true]
  constructor
  · simp [BitVec.toNat_ofNat]
    omega
  · simp [BitVec.toNat_ofNat]
    omega

/-- Original `num_to_str_every`: every character of the decimal rendering is
    a decimal digit. -/
private theorem holNumToDecString_all_digit (i : Nat) :
    (holNumToDecString i).all holIsDigit = true := by
  unfold holNumToDecString holN2s
  rw [List.all_eq_true]
  intro c hc
  rw [List.mem_reverse] at hc
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
  exact holIsDigit_holHex d (holN2l_lt 10 i d (by decide) hd)

@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_every"]
theorem num_to_str_every (i : Nat) (s : List HolChar)
    (h : numToStr i = MlString.implode s) : s.all holIsDigit = true := by
  rw [num_to_str_thm] at h
  injection h with h
  rw [← h]
  exact holNumToDecString_all_digit i

/-- Original `num_to_str_imp_cons`: the decimal rendering starts with a digit
    and the rest is all digits. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_imp_cons"]
theorem num_to_str_imp_cons (i : Nat) (s : List HolChar)
    (h : numToStr i = MlString.implode s) :
    ∃ x xs, s = x :: xs ∧ holIsDigit x = true ∧ xs.all holIsDigit = true := by
  rw [num_to_str_thm] at h
  injection h with h
  have hne : holNumToDecString i ≠ [] := by
    unfold holNumToDecString holN2s
    simp [holN2l_ne_nil]
  have hall := holNumToDecString_all_digit i
  obtain ⟨x, xs, hx⟩ := List.exists_cons_of_ne_nil hne
  have hall' : (x :: xs).all holIsDigit = true := by
    rw [← hx]
    exact hall
  simp only [List.all_cons, Bool.and_eq_true] at hall'
  exact ⟨x, xs, by rw [← h, hx], hall'.1, hall'.2⟩

private theorem holUnhex_holHex_digit (d : Nat) (h : d < 10) : holUnhex (holHex d) = d := by
  have hto : ∀ k, k < 256 → (BitVec.ofNat 8 k).toNat = k := by
    intro k hk
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hc : holHex d = BitVec.ofNat 8 (48 + d) := by
    simp [holHex, h]
  have hn : (BitVec.ofNat 8 (48 + d)).toNat = 48 + d := hto _ (by omega)
  simp only [hc, holUnhex, hn]
  rw [ite_eq_left (by omega : 48 ≤ 48 + d ∧ 48 + d ≤ 57)]
  omega

private theorem map_holUnhex_holHex_digit (l : List Nat) (h : ∀ d ∈ l, d < 10) :
    l.map (holUnhex ∘ holHex) = l := by
  induction l with
  | nil => rfl
  | cons d rest ih =>
    have hd : d < 10 := h d (by simp)
    have hrest : ∀ x ∈ rest, x < 10 := fun x hx => h x (by simp [hx])
    simp only [List.map_cons, Function.comp_apply, holUnhex_holHex_digit d hd, ih hrest]

/-- Decimal rendering then decoding is the identity (base-10 analogue of the
    reviewed `num_from_hex_string_num_to_hex_string`). -/
theorem holNumFromDecString_numToDecString (n : Nat) :
    holNumFromDecString (holNumToDecString n) = n := by
  have hmap : (holN2l 10 n).map (holUnhex ∘ holHex) = holN2l 10 n :=
    map_holUnhex_holHex_digit _ (fun d hd => holN2l_lt 10 n d (by decide) hd)
  simp only [holNumFromDecString, holNumToDecString, holN2s, holS2n,
    List.reverse_reverse, List.map_map]
  rw [hmap]
  exact holL2n_holN2l 10 (by decide) n

private theorem holNumToDecString_inj (n0 n1 : Nat)
    (h : holNumToDecString n0 = holNumToDecString n1) : n0 = n1 := by
  have h' := congrArg holNumFromDecString h
  rw [holNumFromDecString_numToDecString, holNumFromDecString_numToDecString] at h'
  exact h'

/-- Original `num_to_str_11`: the decimal rendering is injective. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_11"]
theorem num_to_str_11 (n0 n1 : Nat) : numToStr n0 = numToStr n1 ↔ n0 = n1 := by
  constructor
  · intro h
    rw [num_to_str_thm, num_to_str_thm] at h
    exact holNumToDecString_inj n0 n1 (MlString.implode.inj h)
  · intro h
    rw [h]

/-- Appending a non-digit to an all-digit string identifies the split point:
    the two digit prefixes are equal and so are the non-digit tails. -/
private theorem append_nonDigit_cancel (s1 s2 xs1 xs2 : List HolChar) (x1 x2 : HolChar)
    (hd1 : s1.all holIsDigit = true) (hd2 : s2.all holIsDigit = true)
    (hnd1 : holIsDigit x1 = false) (hnd2 : holIsDigit x2 = false)
    (h : s1 ++ (x1 :: xs1) = s2 ++ (x2 :: xs2)) :
    s1 = s2 ∧ x1 :: xs1 = x2 :: xs2 := by
  have hnd1' : holIsDigit x1 ≠ true := by
    rw [hnd1]
    decide
  have hnd2' : holIsDigit x2 ≠ true := by
    rw [hnd2]
    decide
  induction s1 generalizing s2 with
  | nil =>
    cases s2 with
    | nil => exact ⟨rfl, h⟩
    | cons y s2' =>
      simp only [List.nil_append] at h
      have hy : holIsDigit y = true := List.all_eq_true.mp hd2 y (by simp)
      have hyx : x1 = y := by injection h with hyx _
      subst hyx
      exact absurd hy hnd1'
  | cons y s1' ih =>
    have hd1' : s1'.all holIsDigit = true := by
      have := hd1
      simp only [List.all_cons, Bool.and_eq_true] at this
      exact this.2
    cases s2 with
    | nil =>
      simp only [List.nil_append] at h
      have hy : holIsDigit y = true := List.all_eq_true.mp hd1 y (by simp)
      have hyx : y = x2 := by injection h with hyx _
      subst hyx
      exact absurd hy hnd2'
    | cons z s2' =>
      have hd2' : s2'.all holIsDigit = true := by
        have := hd2
        simp only [List.all_cons, Bool.and_eq_true] at this
        exact this.2
      injection h with hyz htail
      obtain ⟨hs, hxs⟩ := ih s2' hd1' hd2' htail
      exact ⟨by rw [hyz, hs], hxs⟩

/-- Original `num_to_str_APPEND_11`: two decimal renderings that agree up to
    the first appended non-digit character have equal numerals. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "num_to_str_APPEND_11"]
theorem num_to_str_APPEND_11 (s1 : List HolChar) (x1 : HolChar) (xs1 : List HolChar)
    (s2 : List HolChar) (x2 : HolChar) (xs2 : List HolChar) (n1 n2 : Nat)
    (h : s1 ++ (x1 :: xs1) = s2 ++ (x2 :: xs2) ∧
         numToStr n1 = MlString.implode s1 ∧
         numToStr n2 = MlString.implode s2 ∧
         holIsDigit x1 = false ∧ holIsDigit x2 = false) :
    n1 = n2 ∧ x1 :: xs1 = x2 :: xs2 := by
  obtain ⟨hstr, h1, h2, hnd1, hnd2⟩ := h
  by_cases heq : n1 = n2
  · subst heq
    have hs : s1 = s2 := MlString.implode.inj (h1.symm.trans h2)
    rw [hs] at hstr
    exact ⟨rfl, List.append_cancel_left hstr⟩
  · by_cases hs : s1 = s2
    · subst hs
      exact ⟨(num_to_str_11 n1 n2).mp (h1.trans h2.symm), List.append_cancel_left hstr⟩
    · have hd1 := num_to_str_every n1 s1 h1
      have hd2 := num_to_str_every n2 s2 h2
      exact absurd (append_nonDigit_cancel s1 s2 xs1 xs2 x1 x2 hd1 hd2 hnd1 hnd2 hstr).1 hs

private theorem fromCharUnsafe_eq_holUnhex (c : HolChar) (hc : holIsDigit c = true) :
    fromCharUnsafe c = holUnhex c := by
  have hd : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simpa [holIsDigit, Bool.and_eq_true] using hc
  obtain ⟨lo, hi⟩ := hd
  have hunhex : holUnhex c = c.toNat - 48 := by
    unfold holUnhex
    rw [ite_eq_left ⟨lo, hi⟩]
  rw [fromChar_unsafe_thm c hc, hunhex]
  unfold holNumFromDecString holS2n holL2n
  simp only [List.reverse_cons, List.reverse_nil, List.map_cons, List.map_nil, List.nil_append,
    holL2n]
  rw [hunhex, Nat.mod_eq_of_lt (by omega), Nat.mul_zero, Nat.add_zero]

private theorem holNumFromDecString_append_singleton (l : List HolChar) (x : HolChar)
    (hx : holIsDigit x = true) :
    holNumFromDecString (l ++ [x]) = holUnhex x + 10 * holNumFromDecString l := by
  have hd : 48 ≤ x.toNat ∧ x.toNat ≤ 57 := by
    simpa [holIsDigit, Bool.and_eq_true] using hx
  obtain ⟨lo, hi⟩ := hd
  have hunhex_lt : holUnhex x < 10 := by
    unfold holUnhex
    rw [ite_eq_left ⟨lo, hi⟩]
    omega
  unfold holNumFromDecString holS2n
  simp only [List.reverse_append, List.reverse_singleton, List.map_cons,
    List.singleton_append, holL2n]
  rw [Nat.mod_eq_of_lt hunhex_lt]

/-- Original `fromChars_range_unsafe_thm`: the unchecked chunked parser on an
    all-digit string is its decimal decode. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_unsafe_thm"]
theorem fromChars_range_unsafe_thm (str : List HolChar) (h : str.all holIsDigit = true) :
    fromCharsRangeUnsafe 0 str.length (.implode str) = holNumFromDecString str := by
  have key : ∀ n, n ≤ str.length →
      fromCharsRangeUnsafe 0 n (.implode str) = holNumFromDecString (str.take n) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [fromCharsRangeUnsafe]
      unfold holNumFromDecString holS2n holL2n
      simp
    | succ n ih =>
      intro hn
      have hidx : n < str.length := by omega
      rw [fromCharsRangeUnsafe, ih (by omega)]
      have hdigit : holIsDigit str[n] = true :=
        List.all_eq_true.mp h _ (List.getElem_mem hidx)
      have hstrsub : strsub (.implode str) (0 + n) = str[n] := by
        rw [strsub, MlString.explode_implode]
        simpa using holEl_eq_getElem n str hidx
      rw [hstrsub, List.take_succ_eq_append_getElem hidx,
        holNumFromDecString_append_singleton _ _ hdigit, fromCharUnsafe_eq_holUnhex _ hdigit]
      omega
  rw [key str.length (Nat.le_refl _), List.take_length]

/-- Original `fromChars_range_unsafe_split`: the chunked parser splits into a
    shifted high part and the trailing `m` digits. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_unsafe_split"]
theorem fromChars_range_unsafe_split (m n : Nat) (s : MlString) (h : m ≠ 0 ∧ m < n) :
    fromCharsRangeUnsafe 0 n s =
      10 ^ m * fromCharsRangeUnsafe 0 (n - m) s + fromCharsRangeUnsafe (n - m) m s := by
  induction m generalizing n with
  | zero => exact absurd rfl h.1
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n' =>
      cases k with
      | zero =>
        have hsub : n' + 1 - 1 = n' := by omega
        rw [hsub]
        rw [fromCharsRangeUnsafe, fromCharsRangeUnsafe, fromCharsRangeUnsafe]
        simp only [Nat.add_zero, Nat.zero_add]
        omega
      | succ j =>
        have h1 : n' + 1 - (j + 2) = n' - (j + 1) := by omega
        have hlt : j + 1 < n' := by omega
        have hidx : n' - (j + 1) + (j + 1) = n' := by omega
        rw [h1]
        rw [fromCharsRangeUnsafe, fromCharsRangeUnsafe]
        rw [hidx]
        rw [ih n' ⟨by omega, hlt⟩]
        rw [Nat.zero_add]
        rw [Nat.pow_succ 10 (j + 1), Nat.add_mul, Nat.mul_assoc, Nat.add_assoc,
          Nat.mul_assoc, Nat.mul_comm (fromCharsRangeUnsafe 0 (n' - (j + 1)) s) 10]

/-- Original `fromChars_range_unsafe_eq`: on strings long enough the chunked
    unchecked parser agrees with the plain unchecked one. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_unsafe_eq"]
theorem fromChars_range_unsafe_eq (n : Nat) (s : MlString) (h : n ≤ strlen s) :
    fromCharsUnsafe n s = fromCharsRangeUnsafe 0 n s := by
  revert h
  induction n, s using fromCharsUnsafe.induct with
  | case1 x =>
    intro _
    rw [fromCharsUnsafe, fromCharsRangeUnsafe]
  | case2 n str hle =>
    intro _
    rw [fromCharsUnsafe, ite_eq_left hle, fromCharsRangeUnsafe]
  | case3 n str hgt n' ih =>
    intro hn
    rw [fromCharsUnsafe, ite_eq_right hgt]
    dsimp only
    have hn' : n' ≤ strlen str := Nat.le_trans (Nat.sub_le _ _) hn
    rw [ih hn']
    unfold padLenDEC maxSmallDEC expForDecEnc
    have hsp := fromChars_range_unsafe_split 8 (n + 1) str
      ⟨by decide, Nat.lt_of_not_le hgt⟩
    rw [hsp, Nat.mul_comm (fromCharsRangeUnsafe 0 n' str) (10 ^ 8)]
    rfl

/-- Original `fromString_unsafe_thm`: the unchecked integer parser decodes a
    string whose head is `~` (negation) or a digit. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_unsafe_thm"]
theorem fromString_unsafe_thm (str : List HolChar)
    (h : (holHd str ≠ BitVec.ofNat 8 126 → str.all holIsDigit = true) ∧
         (holHd str = BitVec.ofNat 8 126 → (str.drop 1).all holIsDigit = true)) :
    fromStringUnsafe (.implode str) =
      if holHd str = BitVec.ofNat 8 126
      then -(Int.ofNat (holNumFromDecString (str.drop 1)))
      else Int.ofNat (holNumFromDecString str) := by
  obtain ⟨h1, h2⟩ := h
  cases str with
  | nil =>
    rw [fromStringUnsafe, strlen_eq_explode_length, MlString.explode_implode]
    simp only [List.length_nil, ite_eq_left]
    split
    · simp [holNumFromDecString, holS2n, holL2n]
    · simp [holNumFromDecString, holS2n, holL2n]
  | cons x xs =>
    have hstrlen' : strlen (.implode (x :: xs)) = xs.length + 1 := by
      rw [strlen_eq_explode_length, MlString.explode_implode]
      simp
    have hsub0 : strsub (.implode (x :: xs)) 0 = x := by
      rw [strsub, MlString.explode_implode]
      exact (holEl_eq_getElem 0 (x :: xs) (by simp)).trans
        (List.getElem_cons_zero x xs (by simp))
    rw [fromStringUnsafe, hstrlen', holHd]
    rw [ite_eq_right (by omega : ¬ (xs.length + 1 = 0))]
    rw [hsub0]
    by_cases hhead : x = BitVec.ofNat 8 126
    · have hsub : substring (.implode (x :: xs)) 1 xs.length = .implode xs := by
        simp [substring, MlString.explode_implode, hstrlen']
      have hlen : xs.length ≤ strlen (.implode xs) := by
        rw [strlen_eq_explode_length, MlString.explode_implode]
      have heq : fromCharsUnsafe xs.length (.implode xs) =
          fromCharsRangeUnsafe 0 xs.length (.implode xs) :=
        fromChars_range_unsafe_eq xs.length (.implode xs) hlen
      have hxs : xs.all holIsDigit = true := by
        have hd := h2 hhead
        simpa using hd
      have hkey : fromCharsUnsafe xs.length (.implode xs) = holNumFromDecString xs := by
        rw [heq]
        exact fromChars_range_unsafe_thm xs hxs
      rw [Nat.add_sub_cancel]
      rw [hsub]
      rw [hkey]
      rw [hhead]
      simp
    · have hlen2 : xs.length + 1 ≤ strlen (.implode (x :: xs)) := by
        rw [hstrlen']
      have heq2 : fromCharsUnsafe (xs.length + 1) (.implode (x :: xs)) =
          fromCharsRangeUnsafe 0 (xs.length + 1) (.implode (x :: xs)) :=
        fromChars_range_unsafe_eq (xs.length + 1) (.implode (x :: xs)) hlen2
      have hxs2 : (x :: xs).all holIsDigit = true := h1 hhead
      have hkey2 : fromCharsRangeUnsafe 0 (xs.length + 1) (.implode (x :: xs)) =
          holNumFromDecString (x :: xs) := by
        have hthm := fromChars_range_unsafe_thm (x :: xs) hxs2
        simpa using hthm
      rw [heq2]
      rw [hkey2]
      simp [hhead]

/-- Original `fromChars_range_IS_SOME_IFF`: the bounded checked parser succeeds
    exactly on decimal digits. The proof follows HOL's `Induct_on y`; the explicit
    index/bound bookkeeping and the two `fromChar` cases make it about 4x the
    10-line HOL script (HOL collapses them with `fs[IS_SOME_EXISTS]`/`DNF_ss`). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_range_IS_SOME_IFF"]
theorem fromChars_range_IS_SOME_IFF (s : MlString) (x y : Nat)
    (h : x + y ≤ strlen s) :
    (fromCharsRange x y s).isSome = true ↔
      ((s.explode.drop x).take y).all holIsDigit = true := by
  induction y generalizing x with
  | zero =>
    rw [fromCharsRange]
    simp
  | succ y ih =>
    have hidx : x + y < s.explode.length := by
      rw [← strlen_eq_explode_length]
      omega
    have htake_len : y < (s.explode.drop x).length := by
      rw [List.length_drop]
      omega
    have htake : (s.explode.drop x).take (y + 1) =
        (s.explode.drop x).take y ++ [(s.explode.drop x)[y]] :=
      List.take_succ_eq_append_getElem htake_len
    have hget : (s.explode.drop x)[y] = s.explode[x + y] :=
      List.getElem_drop (h := htake_len)
    have hstrsub : strsub s (x + y) = s.explode[x + y] := by
      rw [strsub]
      exact holEl_eq_getElem (x + y) s.explode hidx
    have hih := ih x (by omega)
    rw [fromCharsRange]
    cases hF : fromCharsRange x y s with
    | none =>
      have h2 : ((s.explode.drop x).take y).all holIsDigit = false := by
        rw [hF] at hih
        simpa using hih
      rw [htake, List.all_append, h2]
      simp [Option.map_none]
    | some a =>
      have h2 : ((s.explode.drop x).take y).all holIsDigit = true := by
        rw [hF] at hih
        simpa using hih
      have hdigit : holIsDigit s.explode[x + y] =
          (fromChar (strsub s (x + y))).isSome := by
        rw [← hstrsub]
        have hh := fromChar_IS_SOME_IFF (strsub s (x + y))
        cases hd : fromChar (strsub s (x + y)) with
        | none => simpa [hd] using hh.symm
        | some b => simpa [hd] using hh.symm
      rw [htake, List.all_append, hget]
      simp only [List.all_cons, List.all_nil, Bool.and_true, h2, hdigit]
      cases hd : fromChar (strsub s (x + y)) with
      | none => simp
      | some b => simp

/-- Original `toString_len` (source-local): a decimal rendering has at least one
    character, so its length plus one is at least two. HOL closes this with
    `Cases_on toString i`; Lean needs the nonemptiness lemma explicitly (about 8
    lines against 1). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "toString_len"]
theorem toString_len (i : Nat) : strlen (numToStr i) + 1 ≥ 2 := by
  rw [num_to_str_thm, strlen_eq_explode_length, MlString.explode_implode]
  have hne : holNumToDecString i ≠ [] :=
    num_to_str_not_nil i (holNumToDecString i) (by rw [num_to_str_thm])
  cases hl : holNumToDecString i with
  | nil => exact absurd hl hne
  | cons x xs => simp

/-- Original `fromString_hd` (source-local): the head of a decimal rendering is
    a digit. HOL reads it off `EVERY_isDigit_num_to_dec_string`; Lean unfolds the
    rendering and takes the first conjunct of the `all` split (about 4x). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_hd"]
theorem fromString_hd (i : Nat) (c : HolChar)
    (h : holHd (numToStr i).explode = c) : holIsDigit c = true := by
  rw [num_to_str_thm, MlString.explode_implode] at h
  have hne : holNumToDecString i ≠ [] :=
    num_to_str_not_nil i (holNumToDecString i) (by rw [num_to_str_thm])
  cases hl : holNumToDecString i with
  | nil => exact absurd hl hne
  | cons x xs =>
    rw [hl] at h
    simp only [holHd] at h
    rw [← h]
    have hev := num_to_str_every i (x :: xs) (by rw [num_to_str_thm, hl])
    rw [List.all_cons, Bool.and_eq_true] at hev
    exact hev.1

/-- Original `toString_len_1` (source-local): the head of a decimal rendering is
    never the sign character. HOL refutes it with `fromString_hd` and `EVAL_TAC`;
    Lean derives the digit bounds and contradicts each literal (about 4x). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "toString_len_1"]
theorem toString_len_1 (i : Nat) :
    holHd (numToStr i).explode ≠ BitVec.ofNat 8 126 ∧
    holHd (numToStr i).explode ≠ BitVec.ofNat 8 45 ∧
    holHd (numToStr i).explode ≠ BitVec.ofNat 8 43 := by
  have hd := fromString_hd i (holHd (numToStr i).explode) rfl
  have hb : 48 ≤ (holHd (numToStr i).explode).toNat ∧
      (holHd (numToStr i).explode).toNat ≤ 57 := by
    simpa [holIsDigit, Bool.and_eq_true] using hd
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    rw [hc] at hb
    simp at hb
  · intro hc
    rw [hc] at hb
    simp at hb
  · intro hc
    rw [hc] at hb
    simp at hb

/-- Original `fromChars_IS_SOME_IFF`: the checked parser succeeds exactly on
    digit-only strings. The proof follows HOL's `recInduct fromChars_ind`: the
    small chunk delegates to `fromChars_range_IS_SOME_IFF`, the large chunk splits
    the take into the recursive part and the final chunk. HOL collapses the four
    cases with `fs[IS_SOME_EXISTS, EQ_IMP_THM, DNF_ss]`; the explicit case split
    makes this about 3.4x its 34 lines, noted here and in the manifest. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromChars_IS_SOME_IFF"]
theorem fromChars_IS_SOME_IFF (n : Nat) (s : MlString)
    (h : n ≤ strlen s ∧ 1 ≤ n) :
    (fromChars n s).isSome = true ↔ ((s.explode.take n).all holIsDigit = true) := by
  obtain ⟨hn, hpos⟩ := h
  revert hn hpos
  induction n, s using fromChars.induct with
  | case1 x =>
    intro hn hpos
    omega
  | case2 n str hsmall =>
    intro hn hpos
    rw [fromChars, ite_eq_left hsmall,
      fromChars_range_IS_SOME_IFF str 0 (n + 1) (by omega)]
    simp
  | case3 n str hbig n' front back a b hback hfront ih =>
    intro hn hpos
    have hpd : padLenDEC = 8 := rfl
    have hn' : n + 1 - padLenDEC ≤ strlen str := by omega
    have hpos' : 1 ≤ n + 1 - padLenDEC := by
      rw [hpd] at hbig ⊢
      omega
    have hsum : n + 1 = (n + 1 - padLenDEC) + padLenDEC := by
      rw [hpd]
      omega
    have hprefix : ∀ k, k ≤ n + 1 →
        ((str.explode.take (n + 1)).all holIsDigit = true →
         (str.explode.take k).all holIsDigit = true) := by
      intro k hk hall
      rw [show n + 1 = k + (n + 1 - k) by omega, List.take_add, List.all_append,
        Bool.and_eq_true] at hall
      exact hall.1
    have hsplit : (str.explode.take (n + 1)).all holIsDigit =
        ((str.explode.take (n + 1 - padLenDEC)).all holIsDigit &&
         ((str.explode.drop (n + 1 - padLenDEC)).take padLenDEC).all holIsDigit) := by
      rw [hsum, List.take_add, List.all_append, Nat.add_sub_cancel]
    have hnot : ¬((str.explode.take (n + 1)).all holIsDigit = true) →
        (str.explode.take (n + 1)).all holIsDigit = false := by
      intro h
      cases hh : (str.explode.take (n + 1)).all holIsDigit with
      | false => rfl
      | true => exact absurd hh h
    rw [fromChars, ite_eq_right hbig]
    cases hf : fromChars (n + 1 - padLenDEC) str with
    | none =>
      have hL : ¬((str.explode.take (n + 1)).all holIsDigit = true) := by
        intro hall
        have h2 := hprefix (n + 1 - padLenDEC) (by omega) hall
        rw [← ih hn' hpos'] at h2
        rw [hf] at h2
        simp at h2
      cases hb : fromCharsRange (n + 1 - padLenDEC) padLenDEC str with
      | none => simp [hf, hnot hL]
      | some b' => simp [hf, hnot hL]
    | some a' =>
      cases hb : fromCharsRange (n + 1 - padLenDEC) padLenDEC str with
      | none =>
        have hL : ¬((str.explode.take (n + 1)).all holIsDigit = true) := by
          intro hall
          rw [hsplit, Bool.and_eq_true] at hall
          rw [← fromChars_range_IS_SOME_IFF str _ _ (by omega)] at hall
          rw [hb] at hall
          simp at hall
        simp [hb, hnot hL]
      | some b' =>
        simp only [hf, hb, Option.map_some, Option.isSome_some]
        rw [hsplit, Bool.and_eq_true]
        simp only [true_iff]
        have hfa : (fromChars (n + 1 - padLenDEC) str).isSome = true := by
          rw [hf]
          rfl
        have hbb : (fromCharsRange (n + 1 - padLenDEC) padLenDEC str).isSome = true := by
          rw [hb]
          rfl
        exact ⟨(ih hn' hpos').mp hfa,
          (fromChars_range_IS_SOME_IFF str _ _ (by omega)).mp hbb⟩
  | case4 n str hbig n' front back hnone ih =>
    intro hn hpos
    have hpd : padLenDEC = 8 := rfl
    have hn' : n + 1 - padLenDEC ≤ strlen str := by omega
    have hpos' : 1 ≤ n + 1 - padLenDEC := by
      rw [hpd] at hbig ⊢
      omega
    have hsum : n + 1 = (n + 1 - padLenDEC) + padLenDEC := by
      rw [hpd]
      omega
    have hprefix : ∀ k, k ≤ n + 1 →
        ((str.explode.take (n + 1)).all holIsDigit = true →
         (str.explode.take k).all holIsDigit = true) := by
      intro k hk hall
      rw [show n + 1 = k + (n + 1 - k) by omega, List.take_add, List.all_append,
        Bool.and_eq_true] at hall
      exact hall.1
    have hsplit : (str.explode.take (n + 1)).all holIsDigit =
        ((str.explode.take (n + 1 - padLenDEC)).all holIsDigit &&
         ((str.explode.drop (n + 1 - padLenDEC)).take padLenDEC).all holIsDigit) := by
      rw [hsum, List.take_add, List.all_append, Nat.add_sub_cancel]
    have hnot : ¬((str.explode.take (n + 1)).all holIsDigit = true) →
        (str.explode.take (n + 1)).all holIsDigit = false := by
      intro h
      cases hh : (str.explode.take (n + 1)).all holIsDigit with
      | false => rfl
      | true => exact absurd hh h
    rw [fromChars, ite_eq_right hbig]
    cases hf : fromChars (n + 1 - padLenDEC) str with
    | none =>
      have hL : ¬((str.explode.take (n + 1)).all holIsDigit = true) := by
        intro hall
        have h2 := hprefix (n + 1 - padLenDEC) (by omega) hall
        rw [← ih hn' hpos'] at h2
        rw [hf] at h2
        simp at h2
      cases hb : fromCharsRange (n + 1 - padLenDEC) padLenDEC str with
      | none => simp [hf, hnot hL]
      | some b' => simp [hf, hnot hL]
    | some a' =>
      cases hb : fromCharsRange (n + 1 - padLenDEC) padLenDEC str with
      | none =>
        have hL : ¬((str.explode.take (n + 1)).all holIsDigit = true) := by
          intro hall
          rw [hsplit, Bool.and_eq_true] at hall
          rw [← fromChars_range_IS_SOME_IFF str _ _ (by omega)] at hall
          rw [hb] at hall
          simp at hall
        simp [hb, hnot hL]
      | some b' =>
        simp only [hf, hb, Option.map_some, Option.isSome_some]
        rw [hsplit, Bool.and_eq_true]
        simp only [true_iff]
        have hfa : (fromChars (n + 1 - padLenDEC) str).isSome = true := by
          rw [hf]
          rfl
        have hbb : (fromCharsRange (n + 1 - padLenDEC) padLenDEC str).isSome = true := by
          rw [hb]
          rfl
        exact ⟨(ih hn' hpos').mp hfa,
          (fromChars_range_IS_SOME_IFF str _ _ (by omega)).mp hbb⟩

/-- Original `fromString_EQ_NONE`: a rendering that starts with a non-digit that is
    not a sign character parses to nothing. HOL derives it with one `drule` on
    `fromChars_IS_SOME_IFF`; Lean spells out the strlen, strsub and `all` facts, so
    it is about 8x the 5-line HOL script, noted here and in the manifest. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_EQ_NONE"]
theorem fromString_EQ_NONE (c : HolChar) (x : List HolChar)
    (h : holIsDigit c = false ∧ c ≠ BitVec.ofNat 8 43 ∧
      c ≠ BitVec.ofNat 8 126 ∧ c ≠ BitVec.ofNat 8 45) :
    fromString (MlString.implode (c :: x)) = none := by
  obtain ⟨hdigit, hplus, htilde, hminus⟩ := h
  have hstrlen : strlen (MlString.implode (c :: x)) = x.length + 1 := by
    rw [strlen_eq_explode_length, MlString.explode_implode]
    simp
  have hne0 : strlen (MlString.implode (c :: x)) ≠ 0 := by
    rw [hstrlen]
    simp
  have hpos : 1 ≤ strlen (MlString.implode (c :: x)) := by
    rw [hstrlen]
    simp
  have hsub : strsub (MlString.implode (c :: x)) 0 = c := by
    rw [strsub]
    simp [holEl, holHd, MlString.explode_implode]
  rw [fromString, ite_eq_right hne0, hsub]
  simp only [htilde, hminus, hplus, false_or, ite_false, Option.map_eq_none_iff]
  have hall : ((MlString.implode (c :: x)).explode.take
      (strlen (MlString.implode (c :: x)))).all holIsDigit = false := by
    rw [hstrlen, MlString.explode_implode, List.take_of_length_le (by simp)]
    rw [List.all_cons, hdigit]
    simp
  have hiff := fromChars_IS_SOME_IFF (strlen (MlString.implode (c :: x)))
    (MlString.implode (c :: x)) ⟨by simp [hstrlen], hpos⟩
  have hn : (fromChars (strlen (MlString.implode (c :: x)))
      (MlString.implode (c :: x))).isSome = false := by
    cases hc : (fromChars (strlen (MlString.implode (c :: x)))
        (MlString.implode (c :: x))).isSome with
    | false => rfl
    | true =>
      rw [hiff] at hc
      rw [hall] at hc
      simp at hc
  rw [Option.isSome_eq_false_iff] at hn
  exact Option.isNone_iff_eq_none.mp hn

/-- Original `padLen_DEC_eq`: the decimal chunk width evaluates to `8`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "padLen_DEC_eq"]
theorem padLen_DEC_eq : padLenDEC = 8 := rfl

/-- Original `maxSmall_DEC_def`: the largest value in one decimal chunk. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "maxSmall_DEC_def"]
theorem maxSmall_DEC_def : maxSmallDEC = 100000000 := by
  unfold maxSmallDEC expForDecEnc
  decide

/-- Original `toString_def`: `toString_def1` with `int_to_string_def` unfolded. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "toString_def"]
theorem toString_def (i : Int) :
    holToString i =
      if 0 ≤ i then MlString.implode (numToChars i.toNat 0 0 [])
      else MlString.implode (BitVec.ofNat 8 126 :: numToChars i.natAbs 0 0 []) := by
  unfold holToString intToString
  rfl

/-- A nonempty decimal rendering is a nonempty character list. -/
private theorem holNumToDecString_ne_nil (n : Nat) : holNumToDecString n ≠ [] := by
  unfold holNumToDecString holN2s
  simp [holN2l_ne_nil]

/-- The chunked checked parser returns the decimal decode of a digit string. -/
private theorem fromChars_holNumToDecString (n : Nat) :
    fromChars (holNumToDecString n).length
        (MlString.implode (holNumToDecString n)) = some n := by
  have hall := holNumToDecString_all_digit n
  have hne := holNumToDecString_ne_nil n
  have hpos : 1 ≤ (holNumToDecString n).length := by
    cases h : holNumToDecString n with
    | nil => exact absurd h hne
    | cons x xs => simp
  have hlen : (holNumToDecString n).length ≤
      strlen (MlString.implode (holNumToDecString n)) := by
    rw [strlen_implode]
  rw [fromChars_eq_unsafe _ _ ⟨hall, hlen, hpos⟩]
  rw [fromChars_range_unsafe_eq _ _ hlen, fromChars_range_unsafe_thm _ hall,
    holNumFromDecString_numToDecString]

/-- A decimal digit is never one of the three sign characters. -/
private theorem holIsDigit_ne_sign (c : HolChar) (h : holIsDigit c = true) :
    c ≠ BitVec.ofNat 8 126 ∧ c ≠ BitVec.ofNat 8 45 ∧ c ≠ BitVec.ofNat 8 43 := by
  have hb : 48 ≤ c.toNat ∧ c.toNat ≤ 57 := by
    simpa [holIsDigit, Bool.and_eq_true] using h
  refine ⟨?_, ?_, ?_⟩
  · intro hc
    rw [hc] at hb
    simp at hb
  · intro hc
    rw [hc] at hb
    simp at hb
  · intro hc
    rw [hc] at hb
    simp at hb

/-- Original `fromString_toString_Num`: parsing the decimal rendering of a
    non-negative integer returns it. HOL derives this from `fromString_thm`,
    `EVERY_isDigit_num_to_dec_string` and `toNum_toString`; Lean routes it
    through the chunked-parser lemmas above (about 2x the 11-line script). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_toString_Num"]
theorem fromString_toString_Num (n : Int) (h : 0 ≤ n) :
    fromString (MlString.implode (holNumToDecString n.toNat)) = some n := by
  have hall := holNumToDecString_all_digit n.toNat
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (holNumToDecString_ne_nil n.toNat)
  have hdigit : holIsDigit c = true := by
    rw [hc] at hall
    rw [List.all_cons, Bool.and_eq_true] at hall
    exact hall.1
  have hsign := holIsDigit_ne_sign c hdigit
  have hstrlen : strlen (MlString.implode (holNumToDecString n.toNat)) =
      (holNumToDecString n.toNat).length := strlen_implode _
  have hne0 : strlen (MlString.implode (holNumToDecString n.toNat)) ≠ 0 := by
    rw [hstrlen, hc]
    simp
  have hsub : strsub (MlString.implode (holNumToDecString n.toNat)) 0 = c := by
    rw [hc]
    rw [strsub]
    simp [holEl, holHd, MlString.explode_implode]
  rw [fromString, ite_eq_right hne0, hsub]
  simp only [hsign.1, hsign.2.1, hsign.2.2, false_or, ite_false]
  rw [hstrlen, fromChars_holNumToDecString]
  simp only [Option.map_some]
  exact congrArg some (Int.toNat_of_nonneg h)

/-- Original `fromString_toString`: parsing a decimal rendering returns the
    rendered integer. HOL closes this with `simp [toString_def1]`; Lean splits
    on the sign and replays `fromString_toString_Num` on the digit part. The
    substring/strlen bookkeeping that HOL's simplifier discharges makes the
    proof about 12x its 4 HOL lines, disclosed here and in the manifest
    reviewer note (TOKENS-style explicit case-split relaxation). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_toString"]
theorem fromString_toString (i : Int) : fromString (holToString i) = some i := by
  rw [toString_thm]
  by_cases h : 0 ≤ i
  · rw [ite_eq_right (by omega : ¬ i < 0), List.nil_append]
    have hnat : i.natAbs = i.toNat := by omega
    rw [hnat]
    exact fromString_toString_Num i h
  · rw [ite_eq_left (by omega : i < 0)]
    have hne : holNumToDecString i.natAbs ≠ [] := holNumToDecString_ne_nil i.natAbs
    have hlen : strlen (MlString.implode ([BitVec.ofNat 8 126] ++
        holNumToDecString i.natAbs)) = (holNumToDecString i.natAbs).length + 1 := by
      rw [strlen_implode]
      simp
    have hne0 : strlen (MlString.implode ([BitVec.ofNat 8 126] ++
        holNumToDecString i.natAbs)) ≠ 0 := by
      rw [hlen]
      simp
    have hsub : strsub (MlString.implode ([BitVec.ofNat 8 126] ++
        holNumToDecString i.natAbs)) 0 = BitVec.ofNat 8 126 := by
      rw [strsub]
      simp [holEl, holHd, MlString.explode_implode]
    have hsubstr : substring (MlString.implode ([BitVec.ofNat 8 126] ++
        holNumToDecString i.natAbs)) 1
        (strlen (MlString.implode ([BitVec.ofNat 8 126] ++
          holNumToDecString i.natAbs)) - 1) =
        MlString.implode (holNumToDecString i.natAbs) := by
      rw [hlen, substring, strlen_implode]
      rw [show (holNumToDecString i.natAbs).length + 1 - 1 =
          (holNumToDecString i.natAbs).length by omega]
      have hbound : 1 + (holNumToDecString i.natAbs).length ≤
          ([BitVec.ofNat 8 126] ++ holNumToDecString i.natAbs).length := by
        rw [List.length_append]
        simp
      rw [ite_eq_left hbound]
      rw [MlString.explode_implode, List.drop_one]
      rw [show ([BitVec.ofNat 8 126] ++ holNumToDecString i.natAbs).tail =
          holNumToDecString i.natAbs by rfl]
      rw [List.take_length]
    rw [fromString, ite_eq_right hne0, hsub, hsubstr]
    rw [ite_eq_left (Or.inl rfl)]
    rw [hlen]
    rw [show (holNumToDecString i.natAbs).length + 1 - 1 =
        (holNumToDecString i.natAbs).length by omega]
    rw [fromChars_holNumToDecString]
    have hneg : -(Int.ofNat i.natAbs) = i := by
      rcases Int.natAbs_eq i with h | h
      · omega
      · exact h.symm
    simp only [Option.map_some]
    rw [hneg]

/-- Original `fromNatString_toString`: natural-number parsing of a decimal
    rendering returns the rendered number. HOL closes this with
    `fs [num_to_str_def, fromNatString_def]` and the `[simp]` lemma above. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromNatString_toString"]
theorem fromNatString_toString (n : Nat) : fromNatString (numToStr n) = some n := by
  have hparse : fromString (MlString.implode (holNumToDecString n)) = some (Int.ofNat n) :=
    fromString_toString_Num (Int.ofNat n) (Int.natCast_nonneg n)
  rw [num_to_str_thm]
  unfold fromNatString
  rw [hparse]
  simp

/-- The decimal rendering of a cons is one character longer. -/
private theorem strlen_implode_cons (c : HolChar) (cs : List HolChar) :
    strlen (MlString.implode (c :: cs)) = cs.length + 1 := by
  rw [strlen_implode]
  simp

/-- `strsub` of a rendered cons at index zero is its head. -/
private theorem strsub_implode_cons (c : HolChar) (cs : List HolChar) :
    strsub (MlString.implode (c :: cs)) 0 = c := by
  rw [strsub]
  simp [holEl, holHd, MlString.explode_implode]

/-- Dropping the head of a rendered cons leaves the tail rendering. -/
private theorem substring_implode_cons_tail (c : HolChar) (cs : List HolChar) :
    substring (MlString.implode (c :: cs)) 1
        (strlen (MlString.implode (c :: cs)) - 1) = MlString.implode cs := by
  rw [substring]
  rw [strlen_implode_cons]
  rw [show cs.length + 1 - 1 = cs.length by omega]
  rw [ite_eq_left (by omega : 1 + cs.length ≤ cs.length + 1)]
  rw [MlString.explode_implode]
  simp

/-- The chunked checked parser returns the decimal decode of a nonempty digit
    string. -/
private theorem fromChars_implode_digits (s : List HolChar) (hne : s ≠ [])
    (hall : s.all holIsDigit = true) :
    fromChars s.length (MlString.implode s) = some (holNumFromDecString s) := by
  have hpos : 1 ≤ s.length := by
    cases h : s with
    | nil => exact absurd h hne
    | cons x xs => simp
  have hlen : s.length ≤ strlen (MlString.implode s) := by
    rw [strlen_implode]
  rw [fromChars_eq_unsafe _ _ ⟨hall, hlen, hpos⟩]
  rw [fromChars_range_unsafe_eq _ _ hlen, fromChars_range_unsafe_thm _ hall]

/-- Original `fromString_thm`: the checked parser decodes a signed decimal
    rendering. HOL splits the empty-string case with `Cases`, then drives
    `fromChars_eq_unsafe`, `fromChars_range_unsafe_eq` and
    `fromChars_range_unsafe_thm` through `DEP_REWRITE_TAC` and `metis`; Lean
    splits on the head character explicitly and replays the same chunked-parser
    lemmas (about 3x the 20-line script, noted beside the declaration). -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_thm"]
theorem fromString_thm (str : List HolChar)
    (h : str ≠ [] ∧
      ((holHd str ≠ BitVec.ofNat 8 126 ∧ holHd str ≠ BitVec.ofNat 8 45 ∧
        holHd str ≠ BitVec.ofNat 8 43) → str.all holIsDigit = true) ∧
      ((holHd str = BitVec.ofNat 8 126 ∨ holHd str = BitVec.ofNat 8 45 ∨
        holHd str = BitVec.ofNat 8 43) →
        (str.drop 1).all holIsDigit = true ∧ 2 ≤ str.length)) :
    fromString (MlString.implode str) =
      some (if holHd str = BitVec.ofNat 8 126 ∨ holHd str = BitVec.ofNat 8 45 then
          -(Int.ofNat (holNumFromDecString (str.drop 1)))
        else if holHd str = BitVec.ofNat 8 43 then
          Int.ofNat (holNumFromDecString (str.drop 1))
        else Int.ofNat (holNumFromDecString str)) := by
  obtain ⟨hne, hdigit, hsign⟩ := h
  obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hhd : holHd (c :: cs) = c := rfl
  have hstrlen := strlen_implode_cons c cs
  have hne0 : strlen (MlString.implode (c :: cs)) ≠ 0 := by
    rw [hstrlen]
    simp
  rw [fromString, ite_eq_right hne0, strsub_implode_cons]
  by_cases hneg : c = BitVec.ofNat 8 126 ∨ c = BitVec.ofNat 8 45
  · have hante : holHd (c :: cs) = BitVec.ofNat 8 126 ∨
        holHd (c :: cs) = BitVec.ofNat 8 45 ∨
        holHd (c :: cs) = BitVec.ofNat 8 43 := by
      rw [hhd]
      rcases hneg with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    obtain ⟨hall, hlen2⟩ := hsign hante
    have hcs : cs ≠ [] := by
      intro h
      rw [h] at hlen2
      simp at hlen2
    have hval := fromChars_implode_digits cs hcs hall
    rw [ite_eq_left hneg, hhd, ite_eq_left hneg, substring_implode_cons_tail, hstrlen]
    rw [show cs.length + 1 - 1 = cs.length by omega, hval]
    simp only [Option.map_some]
    rfl
  · by_cases hplus : c = BitVec.ofNat 8 43
    · have hante : holHd (c :: cs) = BitVec.ofNat 8 126 ∨
          holHd (c :: cs) = BitVec.ofNat 8 45 ∨
          holHd (c :: cs) = BitVec.ofNat 8 43 := by
        rw [hhd]
        exact Or.inr (Or.inr hplus)
      obtain ⟨hall, hlen2⟩ := hsign hante
      have hcs : cs ≠ [] := by
        intro h
        rw [h] at hlen2
        simp at hlen2
      have hval := fromChars_implode_digits cs hcs hall
      rw [ite_eq_right hneg, hhd, ite_eq_right hneg, ite_eq_left hplus, ite_eq_left hplus]
      rw [substring_implode_cons_tail, hstrlen]
      rw [show cs.length + 1 - 1 = cs.length by omega, hval]
      simp only [Option.map_some]
      rfl
    · have hante : holHd (c :: cs) ≠ BitVec.ofNat 8 126 ∧
          holHd (c :: cs) ≠ BitVec.ofNat 8 45 ∧
          holHd (c :: cs) ≠ BitVec.ofNat 8 43 := by
        rw [hhd]
        refine ⟨?_, ?_, hplus⟩
        · intro h
          exact hneg (Or.inl h)
        · intro h
          exact hneg (Or.inr h)
      have hd : (c :: cs).all holIsDigit = true := hdigit hante
      have hval := fromChars_implode_digits (c :: cs) (by simp) hd
      have hval' : fromChars (cs.length + 1) (MlString.implode (c :: cs)) =
          some (holNumFromDecString (c :: cs)) := hval
      rw [ite_eq_right hneg, hhd, ite_eq_right hneg, ite_eq_right hplus, ite_eq_right hplus, hstrlen, hval']
      simp only [Option.map_some]

/-- Original `fromString_eq_unsafe`: the source derives it from `fromString_thm`
    with `GSYM fromString_unsafe_thm`, which rewrites nothing because
    `fromString_unsafe_thm`'s right-hand side has a different branch shape; the
    captured statement is therefore identical to `fromString_thm`. Lean keeps
    the same statement and proves it from `fromString_thm`. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_eq_unsafe"]
theorem fromString_eq_unsafe (str : List HolChar)
    (h : str ≠ [] ∧
      ((holHd str ≠ BitVec.ofNat 8 126 ∧ holHd str ≠ BitVec.ofNat 8 45 ∧
        holHd str ≠ BitVec.ofNat 8 43) → str.all holIsDigit = true) ∧
      ((holHd str = BitVec.ofNat 8 126 ∨ holHd str = BitVec.ofNat 8 45 ∨
        holHd str = BitVec.ofNat 8 43) →
        (str.drop 1).all holIsDigit = true ∧ 2 ≤ str.length)) :
    fromString (MlString.implode str) =
      some (if holHd str = BitVec.ofNat 8 126 ∨ holHd str = BitVec.ofNat 8 45 then
          -(Int.ofNat (holNumFromDecString (str.drop 1)))
        else if holHd str = BitVec.ofNat 8 43 then
          Int.ofNat (holNumFromDecString (str.drop 1))
        else Int.ofNat (holNumFromDecString str)) :=
  fromString_thm str h

/-- The head of a decimal rendering is a digit. -/
private theorem holIsDigit_holHd_decString (n : Nat) :
    holIsDigit (holHd (holNumToDecString n)) = true := by
  obtain ⟨c, cs, hc⟩ := List.exists_cons_of_ne_nil (holNumToDecString_ne_nil n)
  have hall := holNumToDecString_all_digit n
  rw [hc] at hall ⊢
  rw [List.all_cons, Bool.and_eq_true] at hall
  exact hall.1

/-- The head of a decimal rendering is never a sign character. -/
private theorem holHd_decString_ne_sign (n : Nat) :
    holHd (holNumToDecString n) ≠ BitVec.ofNat 8 126 ∧
    holHd (holNumToDecString n) ≠ BitVec.ofNat 8 45 ∧
    holHd (holNumToDecString n) ≠ BitVec.ofNat 8 43 :=
  holIsDigit_ne_sign _ (holIsDigit_holHd_decString n)

/-- Original `fromString_int_to_string`: parsing `int_to_string` with a `~` or
    `-` sign returns the rendered integer. HOL rewrites with
    `int_to_string_thm`, applies `fromString_thm` and discharges its premises
    from `EVERY_isDigit_num_to_dec_string`, `toString_len` and
    `toString_len_1`; Lean replays `fromString_thm` after splitting on the
    sign, about 3x the 18-line script, noted beside the declaration. -/
@[hol "cakeml/basis/pure/mlintScript.sml" "fromString_int_to_string"]
theorem fromString_int_to_string (negChar : HolChar) (i : Int)
    (h : negChar = BitVec.ofNat 8 126 ∨ negChar = BitVec.ofNat 8 45) :
    fromString (intToString negChar i) = some i := by
  rw [int_to_string_thm]
  by_cases hneg : i < 0
  · rw [ite_eq_left hneg]
    have hd := holNumToDecString_all_digit i.natAbs
    have hhead : holHd (negChar :: holNumToDecString i.natAbs) = negChar := rfl
    have hdigit : (holHd (negChar :: holNumToDecString i.natAbs) ≠
        BitVec.ofNat 8 126 ∧
        holHd (negChar :: holNumToDecString i.natAbs) ≠ BitVec.ofNat 8 45 ∧
        holHd (negChar :: holNumToDecString i.natAbs) ≠ BitVec.ofNat 8 43) →
        (negChar :: holNumToDecString i.natAbs).all holIsDigit = true := by
      intro hc
      rw [hhead] at hc
      rcases h with hh | hh
      · exact absurd hh hc.1
      · exact absurd hh hc.2.1
    have hsign : (holHd (negChar :: holNumToDecString i.natAbs) =
        BitVec.ofNat 8 126 ∨
        holHd (negChar :: holNumToDecString i.natAbs) = BitVec.ofNat 8 45 ∨
        holHd (negChar :: holNumToDecString i.natAbs) = BitVec.ofNat 8 43) →
        ((negChar :: holNumToDecString i.natAbs).drop 1).all holIsDigit = true ∧
        2 ≤ (negChar :: holNumToDecString i.natAbs).length := by
      intro _
      have hpos : 1 ≤ (holNumToDecString i.natAbs).length := by
        cases hh : holNumToDecString i.natAbs with
        | nil => exact absurd hh (holNumToDecString_ne_nil i.natAbs)
        | cons x xs => simp
      refine ⟨hd, ?_⟩
      rw [List.length_cons]
      omega
    have hval := fromString_thm (negChar :: holNumToDecString i.natAbs)
      ⟨by simp, hdigit, hsign⟩
    change fromString (MlString.implode (negChar :: holNumToDecString i.natAbs)) =
      some i
    have hcond : holHd (negChar :: holNumToDecString i.natAbs) =
        BitVec.ofNat 8 126 ∨
        holHd (negChar :: holNumToDecString i.natAbs) = BitVec.ofNat 8 45 := by
      rw [hhead]
      exact h
    rw [hval, ite_eq_left hcond]
    have hnegEq : -(Int.ofNat i.natAbs) = i := by
      rcases Int.natAbs_eq i with hh | hh
      · omega
      · exact hh.symm
    rw [show (negChar :: holNumToDecString i.natAbs).drop 1 =
        holNumToDecString i.natAbs from rfl,
      holNumFromDecString_numToDecString, hnegEq]
  · rw [ite_eq_right hneg, List.nil_append]
    have hge : 0 ≤ i := by omega
    have hd := holNumToDecString_all_digit i.natAbs
    have hsigns := holHd_decString_ne_sign i.natAbs
    have hdigit : (holHd (holNumToDecString i.natAbs) ≠ BitVec.ofNat 8 126 ∧
        holHd (holNumToDecString i.natAbs) ≠ BitVec.ofNat 8 45 ∧
        holHd (holNumToDecString i.natAbs) ≠ BitVec.ofNat 8 43) →
        (holNumToDecString i.natAbs).all holIsDigit = true := fun _ => hd
    have hsign : (holHd (holNumToDecString i.natAbs) = BitVec.ofNat 8 126 ∨
        holHd (holNumToDecString i.natAbs) = BitVec.ofNat 8 45 ∨
        holHd (holNumToDecString i.natAbs) = BitVec.ofNat 8 43) →
        ((holNumToDecString i.natAbs).drop 1).all holIsDigit = true ∧
        2 ≤ (holNumToDecString i.natAbs).length := by
      intro hc
      rcases hc with hh | hh
      · exact absurd hh hsigns.1
      · rcases hh with hh | hh
        · exact absurd hh hsigns.2.1
        · exact absurd hh hsigns.2.2
    have hval := fromString_thm (holNumToDecString i.natAbs)
      ⟨holNumToDecString_ne_nil i.natAbs, hdigit, hsign⟩
    have hcond : ¬(holHd (holNumToDecString i.natAbs) = BitVec.ofNat 8 126 ∨
        holHd (holNumToDecString i.natAbs) = BitVec.ofNat 8 45) := by
      intro hc
      rcases hc with hh | hh
      · exact hsigns.1 hh
      · exact hsigns.2.1 hh
    rw [hval, ite_eq_right hcond]
    rw [ite_eq_right hsigns.2.2, holNumFromDecString_numToDecString]
    have hnat : i.natAbs = i.toNat := by omega
    rw [hnat]
    exact congrArg some (Int.toNat_of_nonneg hge)

end Flapjack.Basis.Pure.MlInt
