module

public import Flapjack.Misc.Bit
public import Flapjack.Misc.SumNum

@[expose] public section

/-!
# HOL `alignment` and `words` `word_slice`

Counterparts of the pinned `HOL/src/n-bit/alignmentScript.sml` (`align`, `aligned`,
`byte_align`, `byte_aligned`) and of `word_slice_def` from `HOL/src/n-bit/wordsScript.sml`.
HOL `'a word` is `BitVec width` (`words_as_type_indexed_bitvec`), `w ' i` is `w.getLsbD i`,
`^HB` is `width - 1`, and an `FCP i. P i` word is `holFcpWord P`, whose bit `i < width` is
`P i`. `byte_align` uses the specified `LOG2` (`holLOG2`), so at widths below 8 it depends on
the unconstrained `LOG2 0`, exactly as in HOL.
-/

namespace Flapjack

/-- The `FCP i. P i` word whose bit `i` is `P i` for `i < width` (Flapjack infrastructure for
HOL's `fcp$FCP` binder at the word carrier `bool ** 'a`). -/
def holFcpWord {width : Nat} (P : Nat → Bool) : BitVec width :=
  (BitVec.ofBoolListLE ((List.range width).map P)).cast (by simp)

theorem getLsbD_holFcpWord {width : Nat} (P : Nat → Bool) (i : Nat) :
    (holFcpWord (width := width) P).getLsbD i = (decide (i < width) && P i) := by
  unfold holFcpWord
  rw [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE]
  by_cases hi : i < width
  · simp [hi, List.getD_eq_getElem?_getD]
  · simp [hi, List.getD_eq_getElem?_getD]

/-- Exact HOL `word_slice_def` (`wordsScript.sml:238-241`):
`word_slice h l = λw. FCP i. l ≤ i ∧ i ≤ MIN h ^HB ∧ w ' i`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_slice_def" (words_as_type_indexed_bitvec)]
def holWordSlice {width : Nat} [NeZero width] (h l : Nat) (w : BitVec width) : BitVec width :=
  holFcpWord (fun i => decide (l ≤ i ∧ i ≤ min h (width - 1)) && w.getLsbD i)

/-- Exact HOL `word_bits_def` (`wordsScript.sml:243-246`):
`word_bits h l = λw. FCP i. i + l ≤ MIN h ^HB ∧ w ' (i + l)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bits_def" (words_as_type_indexed_bitvec)]
def holWordBits {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) : BitVec width :=
  holFcpWord (fun i => decide (i + l ≤ min h (width - 1)) && w.getLsbD (i + l))

/-- Exact HOL `word_extract_def` (`wordsScript.sml:253-254`):
`word_extract h l = w2w ∘ word_bits h l`.  The two independent HOL word
dimensions are the input and output BitVec widths; `w2w` is `setWidth`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_extract_def" (words_as_type_indexed_bitvec)]
def holWordExtractWidth {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (h l : Nat) (w : BitVec inWidth) : BitVec outWidth :=
  (holWordBits h l w).setWidth outWidth

/-- Exact HOL `word_lsb_def` (`wordsScript.sml:230`): `word_lsb w = w ' 0`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lsb_def" (words_as_type_indexed_bitvec)]
def holWordLsb {width : Nat} [NeZero width] (w : BitVec width) : Bool :=
  w.getLsbD 0

/-- Exact HOL `word_msb_def` (`wordsScript.sml:234`):
`word_msb w = w ' (dimindex - 1)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_msb_def" (words_as_type_indexed_bitvec)]
def holWordMsb {width : Nat} [NeZero width] (w : BitVec width) : Bool :=
  w.getLsbD (width - 1)

/-- Exact HOL `word_bit_def` (`wordsScript.sml:257-258`):
`word_bit b w ⇔ b ≤ ^HB ∧ w ' b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_def" (words_as_type_indexed_bitvec)]
def holWordBit {width : Nat} [NeZero width] (b : Nat) (w : BitVec width) : Bool :=
  decide (b ≤ width - 1) && w.getLsbD b

/-- Exact HOL `bit_count_upto_def` (`wordsScript.sml:293-295`):
`bit_count_upto n w = SUM n (λi. if w ' i then 1 else 0)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "bit_count_upto_def" (words_as_type_indexed_bitvec)]
def holBitCountUpto {width : Nat} [NeZero width] (n : Nat) (w : BitVec width) : Nat :=
  holSum n (fun i => if w.getLsbD i then (1 : Nat) else 0)

/-- Exact HOL `bit_count_def` (`wordsScript.sml:297`):
`bit_count w = bit_count_upto (dimindex (:α)) w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "bit_count_def" (words_as_type_indexed_bitvec)]
def holBitCount {width : Nat} [NeZero width] (w : BitVec width) : Nat :=
  holBitCountUpto width w

/-- Exact HOL `align_def` (`alignmentScript.sml:18`): `align p w = (dimindex (:'a) - 1 '' p) w`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_def" (words_as_type_indexed_bitvec)]
def holAlign {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) : BitVec width :=
  holWordSlice (width - 1) p w

/-- Exact HOL `aligned_def` (`alignmentScript.sml:20`): `aligned p w = (align p w = w)`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_def" (words_as_type_indexed_bitvec)]
def holAligned {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) : Bool :=
  decide (holAlign p w = w)

/-- Exact HOL `byte_align_def` (`alignmentScript.sml:23-25`):
`byte_align w = align (LOG2 (dimindex (:'a) DIV 8)) w`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "byte_align_def" (words_as_type_indexed_bitvec)]
noncomputable def holByteAlign {width : Nat} [NeZero width] (w : BitVec width) : BitVec width :=
  holAlign (holLOG2 (width / 8)) w

/-- Exact HOL `byte_aligned_def` (`alignmentScript.sml:27-29`):
`byte_aligned w = aligned (LOG2 (dimindex (:'a) DIV 8)) w`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "byte_aligned_def" (words_as_type_indexed_bitvec)]
noncomputable def holByteAligned {width : Nat} [NeZero width] (w : BitVec width) : Bool :=
  holAligned (holLOG2 (width / 8)) w

/-- Original `WORD_LOWER_EQ_TRANS` (`wordsScript.sml:4757`): the word order
    `<=+` is transitive. HOL proves it by `PROVE_TAC [WORD_LS,LESS_EQ_TRANS]`;
    Lean reduces it to the `toNat` order and `omega`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_EQ_TRANS"
  (words_as_type_indexed_bitvec)]
theorem holWordLowerEqTrans {width : Nat} [NeZero width] (a b c : BitVec width)
    (h : a ≤ b ∧ b ≤ c) : a ≤ c := by
  obtain ⟨hab, hbc⟩ := h
  rw [BitVec.le_def] at hab hbc ⊢
  omega

/-- Original `align_shift` (`alignmentScript.sml:66`): `align p` clears the low
    `p` bits. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_shift" (words_as_type_indexed_bitvec)]
theorem holAlign_eq_shift {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAlign p w = (w >>> p) <<< p := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holAlign, holWordSlice, getLsbD_holFcpWord, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi, decide_true, Bool.true_and]
  by_cases hp : p ≤ i
  · have : p + (i - p) = i := by omega
    simp [hp, this, show i ≤ width - 1 by omega, show ¬ i < p by omega]
  · simp [hp, show i < p by omega]

/-- Original `align_w2n` (`alignmentScript.sml:74`): `align p w` as a division
    on the natural-number carrier. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_w2n" (words_as_type_indexed_bitvec)]
theorem holAlign_eq_div {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAlign p w = BitVec.ofNat width ((w.toNat / 2 ^ p) * 2 ^ p) := by
  rw [holAlign_eq_shift]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]

/-- Original `aligned_w2n` (`alignmentScript.sml:289`): `aligned p w` holds
    exactly when `2 ^ p` divides `w2n w`, for every `p`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_w2n" (words_as_type_indexed_bitvec)]
theorem holAligned_iff {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAligned p w = true ↔ w.toNat % 2 ^ p = 0 := by
  simp only [holAligned, decide_eq_true_eq, holAlign_eq_div]
  have hle : w.toNat / 2 ^ p * 2 ^ p ≤ w.toNat := Nat.div_mul_le_self _ _
  constructor
  · intro h
    have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle w.isLt)] at ht
    rw [← ht, Nat.mul_mod_left]
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle w.isLt)]
    exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h)

/-- Original `align_bitwise_and` (`alignmentScript.sml:59`):
    `align p w = w && UINT_MAXw << p`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_bitwise_and" 59
  (words_as_type_indexed_bitvec)]
theorem holAlign_and {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAlign p w = w &&& (BitVec.allOnes width <<< p) := by
  rw [holAlign_eq_shift]
  exact BitVec.shiftLeft_ushiftRight

/-- Original `aligned_bitwise_and` (`alignmentScript.sml:150`):
    `aligned p w ⇔ (w && n2w (2 ^ p - 1) = 0w)`. -/
-- Proof length: HOL 10 lines; Lean 51 proof lines (about 5.1x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_bitwise_and" 150
  (words_as_type_indexed_bitvec)]
theorem holAligned_and {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAligned p w = true ↔
      w &&& BitVec.ofNat width (2 ^ p - 1) = 0 := by
  rw [holAligned_iff]
  have h0nat : (0 : BitVec width).toNat = 0 := rfl
  by_cases hp : p ≤ width
  · have hpow : 2 ^ p ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) hp
    have hsub : 2 ^ p - 1 < 2 ^ p := Nat.sub_lt (Nat.two_pow_pos p) (by decide)
    have hlt : 2 ^ p - 1 < 2 ^ width := Nat.lt_of_lt_of_le hsub hpow
    have hmask : (BitVec.ofNat width (2 ^ p - 1)).toNat = 2 ^ p - 1 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    constructor
    · intro hmod
      apply BitVec.eq_of_toNat_eq
      rw [h0nat, BitVec.toNat_and, hmask, Nat.and_two_pow_sub_one_eq_mod]
      exact hmod
    · intro hand
      have hzero := congrArg BitVec.toNat hand
      rw [BitVec.toNat_and, h0nat, hmask,
        Nat.and_two_pow_sub_one_eq_mod] at hzero
      exact hzero
  · have hle : width ≤ p := Nat.le_of_lt (Nat.lt_of_not_le hp)
    have hpow : 2 ^ width ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hle
    obtain ⟨c, hc⟩ := Nat.pow_dvd_pow 2 hle
    have hpos : 0 < c := by
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · rw [h0, Nat.mul_zero] at hc
        exact absurd hc (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos p))
      · exact h0
    have hmaskmod : (2 ^ p - 1) % 2 ^ width = 2 ^ width - 1 := by
      rw [hc]
      have hw := Nat.two_pow_pos width
      rw [show 2 ^ width * c - 1 = 2 ^ width * (c - 1) + (2 ^ width - 1) by
        have hle' := Nat.le_mul_of_pos_right (2 ^ width) hpos
        rw [Nat.mul_sub_one]
        omega]
      rw [Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hmask : (BitVec.ofNat width (2 ^ p - 1)).toNat = 2 ^ width - 1 := by
      rw [BitVec.toNat_ofNat, hmaskmod]
    have hmod : w.toNat % 2 ^ p = w.toNat := by
      apply Nat.mod_eq_of_lt
      exact Nat.lt_of_lt_of_le w.isLt hpow
    rw [hmod]
    constructor
    · intro hzero
      apply BitVec.eq_of_toNat_eq
      rw [h0nat, BitVec.toNat_and, hmask,
        Nat.and_two_pow_sub_one_of_lt_two_pow w.isLt, hzero]
    · intro hand
      have hzero := congrArg BitVec.toNat hand
      rw [BitVec.toNat_and, h0nat, hmask,
        Nat.and_two_pow_sub_one_of_lt_two_pow w.isLt] at hzero
      exact hzero

/-- Original `aligned_0` (`alignmentScript.sml:132`):
    `(∀ p. aligned p 0w) ∧ (∀ w. aligned 0 w)`.  HOL's two word dimensions are
    independent, so Lean binds two independent positive widths. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_0" 132
  (words_as_type_indexed_bitvec)]
theorem holAligned_zero {widthA : Nat} {widthB : Nat} [NeZero widthA] [NeZero widthB] :
    (∀ (p : Nat), holAligned p (0 : BitVec widthA) = true) ∧
      ∀ (w : BitVec widthB), holAligned 0 w = true := by
  constructor
  · intro p
    rw [holAligned_iff]
    simp
  · intro w
    rw [holAligned_iff]
    simp only [Nat.pow_zero, Nat.mod_one]

/-- Original `aligned_ge_dim` (`alignmentScript.sml:144`): once the alignment
    reaches the word dimension, only the zero word is aligned. -/
-- Proof length: HOL 1 line; Lean 13 proof lines (about 13x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_ge_dim" 144
  (words_as_type_indexed_bitvec)]
theorem holAligned_ge_dim {width : Nat} [NeZero width] (p : Nat) (w : BitVec width)
    (h : width ≤ p) : holAligned p w = true ↔ w = 0 := by
  rw [holAligned_iff]
  have hmod : w.toNat % 2 ^ p = w.toNat := by
    apply Nat.mod_eq_of_lt
    exact Nat.lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) h)
  rw [hmod]
  constructor
  · intro hzero
    apply BitVec.eq_of_toNat_eq
    change w.toNat = 0
    exact hzero
  · intro hw
    subst hw
    rfl

/-- Original `aligned_imp` (`alignmentScript.sml:237`): alignment at a finer
    granularity implies alignment at every coarser one. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_imp" 237
  (words_as_type_indexed_bitvec)]
theorem holAligned_imp {width : Nat} [NeZero width] (p q : Nat)
    (w : BitVec width) (h : p < q ∧ holAligned q w = true) :
    holAligned p w = true := by
  obtain ⟨hpq, hq⟩ := h
  rw [holAligned_iff] at hq ⊢
  exact Nat.mod_eq_zero_of_dvd
    (Nat.dvd_trans (Nat.pow_dvd_pow 2 (Nat.le_of_lt hpq))
      (Nat.dvd_of_mod_eq_zero hq))

/-- Original `MOD_0_aligned` (`alignmentScript.sml:301`): a natural number
    divisible by `2 ^ p` is aligned at `p` after `n2w`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "MOD_0_aligned" 301
  (words_as_type_indexed_bitvec)]
theorem holAligned_MOD_zero {width : Nat} [NeZero width] (n p : Nat)
    (h : n % 2 ^ p = 0) : holAligned p (BitVec.ofNat width n : BitVec width) = true := by
  rw [holAligned_iff, BitVec.toNat_ofNat]
  have hdvd : 2 ^ p ∣ n := Nat.dvd_of_mod_eq_zero h
  by_cases hp : p ≤ width
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hp)]
    exact h
  · have hle : width ≤ p := Nat.le_of_lt (Nat.lt_of_not_le hp)
    have hwdvd : 2 ^ width ∣ n := Nat.dvd_trans (Nat.pow_dvd_pow 2 hle) hdvd
    rw [Nat.mod_eq_zero_of_dvd hwdvd]
    exact Nat.zero_mod _

/-- Original `lt_align_eq_0` (`alignmentScript.sml:270`): a word smaller than
    `2 ^ p` aligns to zero at `p`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "lt_align_eq_0" 270
  (words_as_type_indexed_bitvec)]
theorem holAlign_lt_eq_zero {width : Nat} [NeZero width] (a : BitVec width)
    (p : Nat) (h : a.toNat < 2 ^ p) : holAlign p a = 0 := by
  rw [holAlign_eq_div, Nat.div_eq_of_lt h]
  simp

/-- Original `pow2_eq_0` (`alignmentScript.sml:330`): once `2 ^ k` reaches the
    word dimension, its `n2w` image is zero. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "pow2_eq_0" 330
  (words_as_type_indexed_bitvec)]
theorem holPow2_eq_zero {width : Nat} [NeZero width] (k : Nat)
    (h : width ≤ k) : (BitVec.ofNat width (2 ^ k) : BitVec width) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h)]
  change 0 = 0
  rfl

/-- Original `aligned_pow2` (`alignmentScript.sml:337`): `n2w (2 ^ k)` is
    aligned at `k`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_pow2" 337
  (words_as_type_indexed_bitvec)]
theorem holAligned_pow2 {width : Nat} [NeZero width] (k : Nat) :
    holAligned k (BitVec.ofNat width (2 ^ k) : BitVec width) = true := by
  rw [holAligned_iff, BitVec.toNat_ofNat]
  by_cases hk : k < width
  · rw [Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk), Nat.mod_self]
  · have hle : width ≤ k := Nat.le_of_not_gt hk
    rw [Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 hle), Nat.zero_mod]

/-- Original `aligned_or` (`alignmentScript.sml:281`): a bitwise OR is aligned
    at `n` iff both operands are. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_or" 281
  (words_as_type_indexed_bitvec)]
theorem holAligned_or {width : Nat} [NeZero width] (n : Nat) (w v : BitVec width) :
    holAligned n (w ||| v) = true ↔
      holAligned n w = true ∧ holAligned n v = true := by
  simp [holAligned_and, BitVec.and_or_distrib_right, BitVec.or_eq_zero_iff]

/-- Original `aligned_lsl_leq` (`alignmentScript.sml:309`): a left shift by
    `l` is aligned to every `k ≤ l`. -/
-- Proof length: HOL 4 lines; Lean 12 proof lines (about 3x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_lsl_leq" 309
  (words_as_type_indexed_bitvec)]
theorem holAligned_lsl_leq {width : Nat} [NeZero width] (k l : Nat)
    (w : BitVec width) (h : k ≤ l) : holAligned k (w <<< l) = true := by
  rw [holAligned_iff, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  by_cases hk : k ≤ width
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk)]
    exact Nat.mod_eq_zero_of_dvd
      (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 h) w.toNat)
  · have hwk : width ≤ k := Nat.le_of_lt (Nat.lt_of_not_le hk)
    have hwl : width ≤ l := Nat.le_trans hwk h
    have hzero : (w.toNat * 2 ^ l) % 2 ^ width = 0 :=
      Nat.mod_eq_zero_of_dvd
        (Nat.dvd_mul_left_of_dvd (Nat.pow_dvd_pow 2 hwl) w.toNat)
    rw [hzero]
    exact Nat.zero_mod _

/-- Original `aligned_lsl` (`alignmentScript.sml:318`): the shifted word
    `w << k` is aligned at `k`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_lsl" 318
  (words_as_type_indexed_bitvec)]
theorem holAligned_lsl {width : Nat} [NeZero width] (k : Nat) (w : BitVec width) :
    holAligned k (w <<< k) = true :=
  holAligned_lsl_leq k k w (Nat.le_refl k)

/-- Original `aligned_mul_shift_1` (`alignmentScript.sml:209`):
    `(1w << p) * w` is aligned at `p`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_mul_shift_1" 209
  (words_as_type_indexed_bitvec)]
theorem holAligned_mul_shift_one {width : Nat} [NeZero width] (p : Nat)
    (w : BitVec width) :
    holAligned p (((1 : BitVec width) <<< p) * w) = true := by
  rw [holAligned_iff]
  by_cases hp : width ≤ p
  · have hzero : (1 : BitVec width) <<< p = 0 := BitVec.shiftLeft_eq_zero hp
    rw [hzero]
    simp
  · have hlt : p < width := Nat.lt_of_not_le hp
    have h1nat : (1 : BitVec width).toNat = 1 := by
      change (BitVec.ofNat width 1).toNat = 1
      rw [BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (Nat.one_lt_two_pow (NeZero.ne width))
    have h1 : ((1 : BitVec width) <<< p).toNat = 2 ^ p := by
      rw [BitVec.toNat_shiftLeft]
      have hsh : ((1 : BitVec width).toNat <<< p) % 2 ^ width = 2 ^ p := by
        rw [h1nat, Nat.shiftLeft_eq, Nat.one_mul]
        exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)
      simpa [Nat.shiftLeft_eq] using hsh
    rw [BitVec.toNat_mul, h1,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.le_of_lt hlt)),
      Nat.mul_mod_right]

/-- HOL `aligned_align` (`alignmentScript.sml:47-51`), at every alignment `p`:
    aligning produces an aligned word, including for the unconstrained `LOG2 0`
    value at widths below 8.  `holAlign_eq_div` writes `align p w` as the low `p`
    bits cleared, so its value is divisible by `2 ^ p` unless `p` exceeds the
    width, in which case the alignment is zero. -/
-- Proof length: HOL 1 line; Lean 12 proof lines (about 12x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_align" (words_as_type_indexed_bitvec)]
theorem holAligned_align {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAligned p (holAlign p w) = true := by
  rw [holAligned_iff, holAlign_eq_div, BitVec.toNat_ofNat]
  by_cases hp : p ≤ width
  · have hdvd : 2 ^ p ∣ w.toNat / 2 ^ p * 2 ^ p := Nat.dvd_mul_left _ _
    have hdvd2 : 2 ^ p ∣ 2 ^ width := Nat.pow_dvd_pow 2 hp
    exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_mod_iff hdvd2).mpr hdvd)
  · have hw : w.toNat / 2 ^ p = 0 := by
      rw [Nat.div_eq_of_lt]
      have hlt := w.isLt
      have hpow : 2 ^ width ≤ 2 ^ p :=
        Nat.pow_le_pow_right (by decide) (Nat.le_of_lt (Nat.lt_of_not_le hp))
      omega
    simp [hw]

/-- Original `align_0` (`alignmentScript.sml:35`): aligning by zero bits is the
    identity. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_0" 35
  (words_as_type_indexed_bitvec)]
theorem holAlign_zero {width : Nat} [NeZero width] (w : BitVec width) :
    holAlign 0 w = w := by
  rw [holAlign_eq_div]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  simp

/-- Original `align_align` (`alignmentScript.sml:41`): alignment is idempotent. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_align" 41
  (words_as_type_indexed_bitvec)]
theorem holAlign_idem {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAlign p (holAlign p w) = holAlign p w := by
  rw [holAlign_eq_div, holAlign_eq_div]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  have hle : w.toNat / 2 ^ p * 2 ^ p ≤ w.toNat := Nat.div_mul_le_self _ _
  have hlt : w.toNat / 2 ^ p * 2 ^ p < 2 ^ width := Nat.lt_of_le_of_lt hle w.isLt
  rw [Nat.mod_eq_of_lt hlt]
  rw [Nat.mul_div_cancel _ (Nat.two_pow_pos p)]
  rw [Nat.mod_eq_of_lt hlt]

private theorem holMask_and {width : Nat} [NeZero width] (l k : Nat) :
    (BitVec.allOnes width <<< l) &&& (BitVec.allOnes width <<< k) =
      BitVec.allOnes width <<< Nat.max k l := by
  by_cases h : k ≤ l
  · have hmax : Nat.max k l = l := Nat.max_eq_right h
    rw [hmax]
    have hM : BitVec.allOnes width <<< l =
        (BitVec.allOnes width <<< (l - k)) <<< k := by
      rw [← BitVec.shiftLeft_add, Nat.sub_add_cancel h]
    rw [hM, BitVec.and_comm, BitVec.allOnes_shiftLeft_and_shiftLeft]
  · have hlk : l ≤ k := Nat.le_of_lt (Nat.lt_of_not_le h)
    have hmax : Nat.max k l = k := Nat.max_eq_left hlk
    rw [hmax]
    have hM : BitVec.allOnes width <<< k =
        (BitVec.allOnes width <<< (k - l)) <<< l := by
      rw [← BitVec.shiftLeft_add, Nat.sub_add_cancel hlk]
    rw [hM, BitVec.allOnes_shiftLeft_and_shiftLeft]

/-- Original `align_align_MAX` (`alignmentScript.sml:323`): composing
    alignments clears the larger number of low bits. -/
-- Proof length: HOL 2 lines; Lean 2 proof lines + 14 helper lines (about 8x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_align_MAX" 323
  (words_as_type_indexed_bitvec)]
theorem holAlign_max {width : Nat} [NeZero width] (k l : Nat) (w : BitVec width) :
    holAlign k (holAlign l w) = holAlign (Nat.max k l) w := by
  simp only [holAlign_and]
  rw [BitVec.and_assoc, holMask_and]

/-- Original `align_aligned` (`alignmentScript.sml:53`): an aligned word is
    unchanged by `align`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_aligned" 53
  (words_as_type_indexed_bitvec)]
theorem holAlign_of_aligned {width : Nat} [NeZero width] (p : Nat)
    (w : BitVec width) (h : holAligned p w = true) :
    holAlign p w = w := by
  simpa [holAligned] using h

/-- Original `byte_align_aligned` (`alignmentScript.sml:464`):
    `byte_aligned x ⇔ byte_align x = x`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "byte_align_aligned" 464
  (words_as_type_indexed_bitvec)]
theorem holByteAligned_iff_byteAlign {width : Nat} [NeZero width]
    (x : BitVec width) : holByteAligned x = true ↔ holByteAlign x = x := by
  simp [holByteAligned, holAligned, holByteAlign]

/-- HOL `byte_aligned (byte_align w)` (`alignmentScript.sml:23-29` combined with
    `aligned_align`): byte-aligning yields a byte-aligned address at every width,
    with the single `LOG2 (width DIV 8)` value used on both sides.  Untagged
    infrastructure. -/
theorem holByteAligned_byteAlign {width : Nat} [NeZero width] (w : BitVec width) :
    holByteAligned (holByteAlign w) = true := by
  unfold holByteAligned holByteAlign
  exact holAligned_align _ w

/-- Original `align_ls` (`alignmentScript.sml:357`): aligning never grows the
    word. `holAlign_eq_div` writes `align p n` as the low `p` bits cleared, so
    its value is at most `n.toNat`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_ls"
  (words_as_type_indexed_bitvec)]
theorem holAlignLs {width : Nat} [NeZero width] (p : Nat) (n : BitVec width) :
    holAlign p n ≤ n := by
  rw [holAlign_eq_div, BitVec.le_def, BitVec.toNat_ofNat]
  have h1 : n.toNat / 2 ^ p * 2 ^ p % 2 ^ width ≤ n.toNat / 2 ^ p * 2 ^ p :=
    Nat.mod_le _ _
  have h2 : n.toNat / 2 ^ p * 2 ^ p ≤ n.toNat := Nat.div_mul_le_self _ _
  omega

/-- Original `aligned_between` (`alignmentScript.sml:387`): a word strictly
    below a byte-aligned word that lies strictly above its alignment is itself
    below it. HOL's conjunction premise is kept as one hypothesis, destructured
    in the proof into `_h1`, `h2`, `h3`; `_h1` (`~aligned p n`) is retained for
    faithfulness even though the conclusion follows without it (if `n` were
    aligned then `align p n = n`).

    `holAligned_iff` gives `m.toNat % 2 ^ p = 0`, so `m.toNat` is
    `(m.toNat / 2 ^ p) * 2 ^ p`; `holAlign_eq_div` plus `Nat.mod_eq_of_lt` turns
    the third premise into `n.toNat / 2 ^ p * 2 ^ p < m.toNat`. Since `n.toNat` is
    at most `n.toNat / 2 ^ p * 2 ^ p + 2 ^ p`, the conclusion follows. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_between"
  (words_as_type_indexed_bitvec)]
theorem holAlignedBetween {width : Nat} [NeZero width] (p : Nat) (n m : BitVec width)
    (h : holAligned p n = false ∧ holAligned p m = true ∧ holAlign p n < m) :
    n < m := by
  obtain ⟨_h1, h2, h3⟩ := h
  rw [BitVec.lt_def] at h3 ⊢
  rw [holAlign_eq_div, BitVec.toNat_ofNat] at h3
  have hm : m.toNat % 2 ^ p = 0 := (holAligned_iff p m).mp h2
  have hpos : 0 < 2 ^ p := Nat.two_pow_pos p
  have hle : n.toNat / 2 ^ p * 2 ^ p ≤ n.toNat := Nat.div_mul_le_self _ _
  have hltw : n.toNat / 2 ^ p * 2 ^ p < 2 ^ width := Nat.lt_of_le_of_lt hle n.isLt
  rw [Nat.mod_eq_of_lt hltw] at h3
  have hmul : m.toNat = m.toNat / 2 ^ p * 2 ^ p := by
    have hd := Nat.div_add_mod m.toNat (2 ^ p)
    rw [Nat.mul_comm (2 ^ p)] at hd
    omega
  have hn : n.toNat < n.toNat / 2 ^ p * 2 ^ p + 2 ^ p := by
    have hmod := Nat.mod_lt n.toNat hpos
    have hd := Nat.div_add_mod n.toNat (2 ^ p)
    rw [Nat.mul_comm (2 ^ p)] at hd
    omega
  have hmge : n.toNat / 2 ^ p * 2 ^ p + 2 ^ p ≤ m.toNat := by
    rw [hmul] at h3 ⊢
    have hq : n.toNat / 2 ^ p < m.toNat / 2 ^ p := Nat.lt_of_mul_lt_mul_right h3
    have hs : n.toNat / 2 ^ p + 1 ≤ m.toNat / 2 ^ p := hq
    have hcalc : (n.toNat / 2 ^ p + 1) * 2 ^ p =
        n.toNat / 2 ^ p * 2 ^ p + 2 ^ p := by
      rw [Nat.add_mul, Nat.one_mul]
    rw [← hcalc]
    exact Nat.mul_le_mul_right _ hs
  omega

/-- Original `byte_align_extract` (`cakeml/misc/miscScript.sml`): at width 32,
    `byte_align` keeps bits 31..2 and zeroes the low two bits.  HOL's `31 >< 2`
    is `extractLsb' 2 30` (LSB-first) and `@@` is `++` (first operand high). -/
@[hol "cakeml/misc/miscScript.sml" "byte_align_extract"]
theorem byteAlign_extract (x : BitVec 32) :
    holByteAlign (width := 32) x = (x.extractLsb' 2 30) ++ (0#2) := by
  rw [holByteAlign, holAlign_eq_shift]
  rw [holLOG2_eq_log2 (by decide), show Nat.log2 4 = 2 by decide]
  ext i hi
  simp only [BitVec.getElem_shiftLeft, BitVec.getElem_ushiftRight]
  grind

/-- Original `byte_align_IN_IMP_IN_range` (`cakeml/misc/miscScript.sml:3612`):
    a byte-aligned word lying inside the range `dm = {w | low ≤+ w ∧ w <+ hi}`
    contains its own byte alignment. HOL's conjunction premise is kept as one
    hypothesis, destructured in the proof into `h1`, `h2`, `_h3`, `h4`;
    `byte_aligned low` (`_h3`) is retained for faithfulness even though HOL's
    proof never uses it (the lower bound follows from `align_ls` alone). -/
@[hol "cakeml/misc/miscScript.sml" "byte_align_IN_IMP_IN_range"
  (words_as_type_indexed_bitvec)]
theorem byteAlignInImpInRange {width : Nat} [NeZero width]
    (a : BitVec width) (dm : BitVec width → Prop) (low hi : BitVec width)
    (h : dm (holByteAlign a) ∧ dm = (fun w => low ≤ w ∧ w < hi) ∧
      holByteAligned low = true ∧ holByteAligned hi = true) :
    dm a := by
  obtain ⟨h1, h2, _h3, h4⟩ := h
  simp only [h2] at h1 ⊢
  obtain ⟨hlo, hhi⟩ := h1
  refine ⟨?_, ?_⟩
  · exact holWordLowerEqTrans low (holByteAlign a) a
      ⟨hlo, holAlignLs (holLOG2 (width / 8)) a⟩
  · by_cases hba : holByteAligned a = true
    · have hb : holByteAlign a = a := by
        unfold holByteAligned holAligned at hba
        unfold holByteAlign
        simpa using hba
      rw [hb] at hhi
      exact hhi
    · have hbb : holByteAligned a = false := by
        cases hv : holByteAligned a
        · rfl
        · exact absurd hv hba
      unfold holByteAligned at hbb
      exact holAlignedBetween (holLOG2 (width / 8)) a hi ⟨hbb, h4, hhi⟩

/-- Full original `aligned_add_sub` (`alignmentScript.sml:182-196`): adding or
subtracting an aligned word preserves alignment, for every `p`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_add_sub" (words_as_type_indexed_bitvec)]
theorem alignedAddSub {width : Nat} [NeZero width] :
    ∀ (p : Nat) (a b : BitVec width), holAligned p b = true →
      holAligned p (a + b) = holAligned p a ∧ holAligned p (a - b) = holAligned p a := by
  intro p a b hb
  rw [holAligned_iff] at hb
  by_cases hp : p ≤ width
  · have hd : 2 ^ p ∣ 2 ^ width := Nat.pow_dvd_pow 2 hp
    have hbd : 2 ^ p ∣ b.toNat := Nat.dvd_of_mod_eq_zero hb
    have hsub : 2 ^ p ∣ 2 ^ width - b.toNat := Nat.dvd_sub hd hbd
    constructor <;> apply Bool.eq_iff_iff.mpr <;>
      rw [holAligned_iff, holAligned_iff]
    · rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ hd, Nat.add_mod, hb, Nat.add_zero, Nat.mod_mod]
    · rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ hd, Nat.add_mod,
        Nat.mod_eq_zero_of_dvd hsub, Nat.zero_add, Nat.mod_mod]
  · have hle : 2 ^ width ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) (by omega)
    have hbz : b.toNat = 0 := by
      rw [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le b.isLt hle)] at hb
      exact hb
    have hb0 : b = 0 := BitVec.eq_of_toNat_eq (by simpa using hbz)
    subst hb0
    simp

/-- Original `aligned_add_sub_cor` (`alignmentScript.sml:202`): adding or
    subtracting two aligned words keeps the result aligned. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_add_sub_cor" 202
  (words_as_type_indexed_bitvec)]
theorem holAligned_add_sub_cor {width : Nat} [NeZero width] (p : Nat)
    (a b : BitVec width) (h : holAligned p a = true ∧ holAligned p b = true) :
    holAligned p (a + b) = true ∧ holAligned p (a - b) = true := by
  obtain ⟨ha, hb⟩ := h
  have hsub := alignedAddSub p a b hb
  exact ⟨hsub.1.trans ha, hsub.2.trans ha⟩

/-- Original `aligned_add_sub_prod` (`alignmentScript.sml:229`): adding or
    subtracting `(1w << p) * x` preserves alignment at `p`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_add_sub_prod" 229
  (words_as_type_indexed_bitvec)]
theorem holAligned_add_sub_prod {width : Nat} [NeZero width] (p : Nat)
    (w x : BitVec width) :
    (holAligned p (w + ((1 : BitVec width) <<< p) * x) = holAligned p w) ∧
      (holAligned p (w - ((1 : BitVec width) <<< p) * x) = holAligned p w) := by
  have hs := alignedAddSub p w (((1 : BitVec width) <<< p) * x)
    (holAligned_mul_shift_one p x)
  exact ⟨hs.1, hs.2⟩

/-- Original `aligned_add_pow` (`alignmentScript.sml:424`): adding a multiple
    of `2 ^ k` (including `2 ^ k` itself) does not change alignment at `k`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_add_pow" 424
  (words_as_type_indexed_bitvec)]
theorem holAligned_add_pow {width : Nat} [NeZero width] :
    (∀ (w : BitVec width) (k : Nat),
      holAligned k (w + (BitVec.ofNat width (2 ^ k) : BitVec width)) =
        holAligned k w) ∧
      ∀ (k n : Nat) (w : BitVec width),
        holAligned k (w + (BitVec.ofNat width (n * 2 ^ k) : BitVec width)) =
          holAligned k w := by
  constructor
  · intro w k
    exact (alignedAddSub k w (BitVec.ofNat width (2 ^ k) : BitVec width)
      (holAligned_pow2 k)).1
  · intro k n w
    have hb : holAligned k (BitVec.ofNat width (n * 2 ^ k) : BitVec width) = true :=
      holAligned_MOD_zero (n * 2 ^ k) k (Nat.mul_mod_left n (2 ^ k))
    exact (alignedAddSub k w (BitVec.ofNat width (n * 2 ^ k) : BitVec width) hb).1

/-- Original `align_lo` (`alignmentScript.sml:370`): a non-aligned word is
    strictly above its alignment. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_lo" 370
  (words_as_type_indexed_bitvec)]
theorem holAlign_lo {width : Nat} [NeZero width] (p : Nat) (n : BitVec width)
    (h : holAligned p n = false) : holAlign p n < n := by
  have hle : (holAlign p n).toNat ≤ n.toNat := BitVec.le_def.mp (holAlignLs p n)
  have hne : (holAlign p n).toNat ≠ n.toNat := by
    intro heq
    have hb : holAlign p n = n := BitVec.eq_of_toNat_eq heq
    have htrue : holAligned p n = true := by
      unfold holAligned
      rw [hb]
      simp
    rw [h] at htrue
    exact Bool.false_ne_true htrue
  rw [BitVec.lt_def]
  exact Nat.lt_of_le_of_ne hle hne

/-- Original `aligned_1_lsb` (`alignmentScript.sml:138`):
    `aligned 1 w = ~word_lsb w`.  HOL's `word_lsb` is rendered by the tagged
    `holWordLsb`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_1_lsb" 138
  (words_as_type_indexed_bitvec)]
theorem holAligned_one_lsb {width : Nat} [NeZero width] (w : BitVec width) :
    holAligned 1 w = !(holWordLsb w) := by
  unfold holWordLsb
  rw [Bool.eq_iff_iff, holAligned_iff]
  simp only [BitVec.getLsbD, Nat.testBit_zero]
  have hmod : w.toNat % 2 = 0 ∨ w.toNat % 2 = 1 := by
    have hlt := Nat.mod_lt w.toNat (by decide : 0 < 2)
    omega
  rcases hmod with h0 | h1
  · simp [h0]
  · simp [h1]

/-- Original `align_add_aligned` (`alignmentScript.sml:248`): adding a word
    whose value is below `2 ^ p` to a `p`-aligned word leaves its alignment
    unchanged. -/
-- Proof length: HOL 16 lines; Lean 43 proof lines (about 2.7x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_add_aligned" 248
  (words_as_type_indexed_bitvec)]
theorem holAlign_add_aligned {width : Nat} [NeZero width] (p : Nat)
    (a b : BitVec width) (h : holAligned p a = true ∧ b.toNat < 2 ^ p) :
    holAlign p (a + b) = a := by
  obtain ⟨ha, hb⟩ := h
  have hmod : a.toNat % 2 ^ p = 0 := (holAligned_iff p a).mp ha
  by_cases hp : p ≤ width
  · have hpowpos : 0 < 2 ^ p := Nat.two_pow_pos p
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq' : a.toNat = 2 ^ p * q := hq
    have hpow : 2 ^ width = 2 ^ (width - p) * 2 ^ p := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hp]
    have hq_bound : q < 2 ^ (width - p) := by
      have halt : 2 ^ p * q < 2 ^ width := by
        rw [← hq']
        exact a.isLt
      rw [hpow] at halt
      rw [Nat.mul_comm (2 ^ p) q] at halt
      exact Nat.lt_of_mul_lt_mul_right halt
    have hsum_lt : a.toNat + b.toNat < 2 ^ width := by
      have hqsucc : q + 1 ≤ 2 ^ (width - p) := hq_bound
      have hcalc : (q + 1) * 2 ^ p = 2 ^ p * q + 2 ^ p := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      have hb_le : b.toNat ≤ 2 ^ p - 1 := by
        have hb' : b.toNat + 1 ≤ 2 ^ p := Nat.succ_le_of_lt hb
        omega
      have hle : a.toNat + b.toNat ≤ 2 ^ p * q + (2 ^ p - 1) := by
        omega
      have hltpow : 2 ^ p - 1 < 2 ^ p :=
        Nat.sub_lt hpowpos (by decide : 0 < 1)
      have hle2 : 2 ^ p * q + (2 ^ p - 1) < 2 ^ width := by
        calc
          2 ^ p * q + (2 ^ p - 1) < 2 ^ p * q + 2 ^ p := by omega
          _ = (q + 1) * 2 ^ p := hcalc.symm
          _ ≤ 2 ^ (width - p) * 2 ^ p := Nat.mul_le_mul_right _ hqsucc
          _ = 2 ^ width := hpow.symm
      omega
    have hsum : (a + b).toNat = a.toNat + b.toNat :=
      BitVec.toNat_add_of_lt hsum_lt
    rw [holAlign_eq_div, hsum, hq']
    rw [Nat.mul_add_div hpowpos, Nat.div_eq_of_lt hb, Nat.add_zero]
    have hq'' : q * 2 ^ p = a.toNat := by rw [hq', Nat.mul_comm]
    rw [hq'', BitVec.ofNat_toNat, BitVec.setWidth_eq]
  · have hwp : width < p := Nat.lt_of_not_le hp
    have ha0 : a = 0 := (holAligned_ge_dim p a (Nat.le_of_lt hwp)).mp ha
    subst ha0
    simpa using holAlign_lt_eq_zero b p hb

/-- Original `align_add_aligned_gen` (`alignmentScript.sml:428`):
    `align p (a + b) = a + align p b` for a `p`-aligned `a`. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_add_aligned_gen" 428
  (words_as_type_indexed_bitvec)]
theorem holAlign_add_aligned_gen {width : Nat} [NeZero width]
    (a : BitVec width) (p : Nat) (b : BitVec width)
    (h : holAligned p a = true) :
    holAlign p (a + b) = a + holAlign p b := by
  have hc_le : holAlign p b ≤ b := holAlignLs p b
  have hc_le_nat : (holAlign p b).toNat ≤ b.toNat := BitVec.le_def.mp hc_le
  let r := b - holAlign p b
  have hbr : holAlign p b + r = b := by
    apply BitVec.eq_of_toNat_eq
    have hsub : r.toNat = b.toNat - (holAlign p b).toNat :=
      BitVec.toNat_sub_of_le hc_le
    have hsum : (holAlign p b).toNat + r.toNat = b.toNat := by
      rw [hsub]
      omega
    rw [BitVec.toNat_add, hsum, Nat.mod_eq_of_lt b.isLt]
  have hr : r.toNat < 2 ^ p := by
    have hsub : r.toNat = b.toNat - (holAlign p b).toNat :=
      BitVec.toNat_sub_of_le hc_le
    rw [hsub]
    by_cases hp : p ≤ width
    · have hcle : (holAlign p b).toNat = (b.toNat / 2 ^ p) * 2 ^ p := by
        rw [holAlign_eq_div, BitVec.toNat_ofNat]
        have hle : b.toNat / 2 ^ p * 2 ^ p ≤ b.toNat := Nat.div_mul_le_self _ _
        have hlt : b.toNat / 2 ^ p * 2 ^ p < 2 ^ width :=
          Nat.lt_of_le_of_lt hle b.isLt
        rw [Nat.mod_eq_of_lt hlt]
      rw [hcle]
      have hdecomp := Nat.div_add_mod b.toNat (2 ^ p)
      have hpos := Nat.two_pow_pos p
      have hmod := Nat.mod_lt b.toNat hpos
      rw [Nat.mul_comm] at hdecomp
      omega
    · have hwp : width < p := Nat.lt_of_not_le hp
      have hzero : holAlign p b = 0 := by
        have hdiv : b.toNat / 2 ^ p = 0 := by
          apply Nat.div_eq_of_lt
          have hpow : 2 ^ width ≤ 2 ^ p :=
            Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hwp)
          omega
        rw [holAlign_eq_div, hdiv]
        simp
      have hle : b.toNat < 2 ^ p := by
        have hpow : 2 ^ width ≤ 2 ^ p :=
          Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hwp)
        omega
      simpa [hsub, hzero] using hle
  have hplus : holAligned p (a + holAlign p b) = true := by
    have hc : holAligned p (holAlign p b) = true := holAligned_align p b
    have hs := alignedAddSub p a (holAlign p b) hc
    exact hs.1.trans h
  have hrew : a + b = (a + holAlign p b) + r := by
    rw [BitVec.add_assoc, hbr]
  rw [hrew]
  exact holAlign_add_aligned p (a + holAlign p b) r ⟨hplus, hr⟩

/-- Original `word_msb_align` (`alignmentScript.sml:346`): aligning below the
    word dimension preserves the most significant bit. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "word_msb_align" 346
  (words_as_type_indexed_bitvec)]
theorem holWordMsb_align {width : Nat} [NeZero width] (p : Nat)
    (w : BitVec width) (h : p < width) :
    holWordMsb (holAlign p w) = holWordMsb w := by
  unfold holWordMsb
  rw [holAlign_and]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_allOnes]
  have h1 : width - 1 < width := by omega
  have h2 : ¬ width - 1 < p := by omega
  have h3 : width - 1 - p < width := by omega
  simp [h1, h2, h3]

/-- Original `word_1_lsl` (`wordsScript.sml:3644`):
`1w << n = n2w (2 ** n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_1_lsl" 3644
  (words_as_type_indexed_bitvec)]
theorem holOne_shiftLeft_eq_ofNat {width : Nat} [NeZero width] (n : Nat) :
    ((1 : BitVec width) <<< n) = BitVec.ofNat width (2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1 : BitVec width).toNat = 1 :=
    BitVec.toNat_one (Nat.pos_of_ne_zero (NeZero.ne width))
  rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq, Nat.one_mul, BitVec.toNat_ofNat]

/-- Original `word_add_n2w` (`wordsScript.sml:1015`):
`n2w m + n2w n = n2w (m + n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_add_n2w" 1015
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_n2w {width : Nat} [NeZero width] (m n : Nat) :
    (BitVec.ofNat width m : BitVec width) + (BitVec.ofNat width n : BitVec width) =
      BitVec.ofNat width (m + n) :=
  (BitVec.ofNat_add m n).symm

/-- Original `word_mul_n2w` (`wordsScript.sml:1022`):
`n2w m * n2w n = n2w (m * n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_mul_n2w" 1022
  (words_as_type_indexed_bitvec)]
theorem holWordMul_n2w {width : Nat} [NeZero width] (m n : Nat) :
    (BitVec.ofNat width m : BitVec width) * (BitVec.ofNat width n : BitVec width) =
      BitVec.ofNat width (m * n) :=
  BitVec.ofNat_mul_ofNat m n

/-- Original `word_lsb_n2w` (`wordsScript.sml:1078`):
`word_lsb (n2w n) = ODD n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lsb_n2w" 1078
  (words_as_type_indexed_bitvec)]
theorem holWordLsb_n2w {width : Nat} [NeZero width] (n : Nat) :
    holWordLsb (BitVec.ofNat width n : BitVec width) = decide (n % 2 = 1) := by
  unfold holWordLsb
  rw [BitVec.getLsbD_ofNat, Nat.testBit_zero]
  have hw : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  simp [hw]

/-- Original `word_msb_n2w` (`wordsScript.sml:1084`):
`word_msb (n2w n) = BIT (dimindex - 1) n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_msb_n2w" 1084
  (words_as_type_indexed_bitvec)]
theorem holWordMsb_n2w {width : Nat} [NeZero width] (n : Nat) :
    holWordMsb (BitVec.ofNat width n : BitVec width) = holBit (width - 1) n := by
  unfold holWordMsb holBit
  rw [BitVec.getLsbD_ofNat]
  have hw : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hlt : width - 1 < width := by omega
  simp [hlt]

/-- Original `w2w_id` (`wordsScript.sml:1600`):
`w2w w : α word = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_id" 1600
  (words_as_type_indexed_bitvec)]
theorem holW2w_id {width : Nat} [NeZero width] (w : BitVec width) :
    w.setWidth width = w :=
  BitVec.setWidth_eq w

/-- Original `WORD_NEG_LMUL` (`wordsScript.sml:3257`):
`-(v * w) = (-v) * w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_LMUL" 3257
  (words_as_type_indexed_bitvec)]
theorem holWordNegLmul {width : Nat} [NeZero width] (v w : BitVec width) :
    -(v * w) = (-v) * w :=
  (BitVec.neg_mul v w).symm

/-- Original `WORD_EXTRACT_ID` (`wordsScript.sml:2376`):
`w2n w < 2 ** SUC h ==> (h >< 0) w = w`. -/
-- Proof length: HOL 8 lines; Lean 17 proof lines (about 2.1x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_ID" 2376
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_id {width : Nat} [NeZero width] (w : BitVec width)
    (h : Nat) (hw : w.toNat < 2 ^ (h + 1)) :
    holWordExtractWidth (inWidth := width) (outWidth := width) h 0 w = w := by
  unfold holWordExtractWidth
  rw [BitVec.setWidth_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord, Nat.add_zero]
  by_cases hle : i ≤ min h (width - 1)
  · simp [hi, hle]
  · have hnot : ¬ i ≤ h := by
      intro hih
      exact hle (Nat.le_min.mpr ⟨hih, by omega⟩)
    have hlt : h + 1 ≤ i := by omega
    have hbound : w.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) hlt)
    have hfalse : w[i] = false := by
      rw [← BitVec.getLsbD_eq_getElem hi]
      exact Nat.testBit_lt_two_pow hbound
    simp [hi, hle, hfalse]

/-- Original `word_lsb` (`wordsScript.sml:1066`):
`word_lsb = word_bit 0`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lsb" 1066
  (words_as_type_indexed_bitvec)]
theorem holWordLsb_eq_wordBit {width : Nat} [NeZero width] :
    (holWordLsb : BitVec width → Bool) = holWordBit 0 := by
  funext w
  unfold holWordLsb holWordBit
  have h0 : 0 ≤ width - 1 := by
    have := Nat.pos_of_ne_zero (NeZero.ne width)
    omega
  simp [h0]

/-- Original `word_msb` (`wordsScript.sml:1072`):
`word_msb = word_bit (dimindex - 1)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_msb" 1072
  (words_as_type_indexed_bitvec)]
theorem holWordMsb_eq_wordBit {width : Nat} [NeZero width] :
    (holWordMsb : BitVec width → Bool) = holWordBit (width - 1) := by
  funext w
  unfold holWordMsb holWordBit
  simp

/-- Original `bit_count_upto_0` (`wordsScript.sml:5724`):
`bit_count_upto 0 w = 0`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "bit_count_upto_0" 5724
  (words_as_type_indexed_bitvec)]
theorem holBitCountUpto_zero {width : Nat} [NeZero width] (w : BitVec width) :
    holBitCountUpto 0 w = 0 := by
  simp [holBitCountUpto, holSum]

/-- Original `bit_count_upto_SUC` (`wordsScript.sml:5730`):
`bit_count_upto (SUC n) w = (if w ' n then 1 else 0) + bit_count_upto n w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "bit_count_upto_SUC" 5730
  (words_as_type_indexed_bitvec)]
theorem holBitCountUpto_succ {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) :
    holBitCountUpto (n + 1) w =
      (if w.getLsbD n then (1 : Nat) else 0) + holBitCountUpto n w := by
  rw [holBitCountUpto, holBitCountUpto]
  rw [holSum]
  rw [Nat.add_comm]

/-- Original `WORD_BITS_OVER_BITWISE` (`wordsScript.sml:2263`):
`(h -- l)` distributes over word bitwise and, or and xor. -/
-- Proof length: HOL 3 lines; Lean 18 proof lines (about 6x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_OVER_BITWISE" 2263
  (words_as_type_indexed_bitvec)]
theorem holWordBits_over_bitwise {width : Nat} [NeZero width] :
    (∀ (h l : Nat) (v w : BitVec width),
      holWordBits h l v &&& holWordBits h l w = holWordBits h l (v &&& w)) ∧
    (∀ (h l : Nat) (v w : BitVec width),
      holWordBits h l v ||| holWordBits h l w = holWordBits h l (v ||| w)) ∧
    ∀ (h l : Nat) (v w : BitVec width),
      holWordBits h l v ^^^ holWordBits h l w = holWordBits h l (v ^^^ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h l v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_and]
    simp [hi, Bool.and_assoc, Bool.and_left_comm, Bool.and_comm]
  · intro h l v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_or]
    simp [hi]
    rw [Bool.and_or_distrib_left]
  · intro h l v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_xor]
    simp [hi]
    rw [Bool.and_xor_distrib_left]

/-- Original `WORD_w2w_OVER_BITWISE` (`wordsScript.sml:2276`):
`w2w` distributes over word bitwise and, or and xor. -/
-- Proof length: HOL 3 lines; Lean 13 proof lines (about 4.3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_w2w_OVER_BITWISE" 2276
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_over_bitwise {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] :
    (∀ (v w : BitVec inWidth),
      (v.setWidth outWidth : BitVec outWidth) &&&
          (w.setWidth outWidth : BitVec outWidth) =
        (v &&& w).setWidth outWidth) ∧
    (∀ (v w : BitVec inWidth),
      (v.setWidth outWidth : BitVec outWidth) |||
          (w.setWidth outWidth : BitVec outWidth) =
        (v ||| w).setWidth outWidth) ∧
    ∀ (v w : BitVec inWidth),
      (v.setWidth outWidth : BitVec outWidth) ^^^
          (w.setWidth outWidth : BitVec outWidth) =
        (v ^^^ w).setWidth outWidth := by
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · intro v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]
  · intro v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp [hi]

/-- Original `WORD_EXTRACT_OVER_BITWISE` (`wordsScript.sml:2286`):
`(h >< l)` distributes over word bitwise and, or and xor. -/
-- Proof length: HOL 2 lines; Lean 10 proof lines (about 5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_OVER_BITWISE" 2286
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_over_bitwise {inWidth : Nat} [NeZero inWidth]
    {outWidthAnd : Nat} [NeZero outWidthAnd]
    {outWidthOr : Nat} [NeZero outWidthOr]
    {outWidthXor : Nat} [NeZero outWidthXor] :
    (∀ (h l : Nat) (v w : BitVec inWidth),
      (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthAnd)
          h l v) &&&
        (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthAnd)
          h l w) =
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthAnd)
          h l (v &&& w)) ∧
    (∀ (h l : Nat) (v w : BitVec inWidth),
      (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthOr)
          h l v) |||
        (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthOr)
          h l w) =
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthOr)
          h l (v ||| w)) ∧
    ∀ (h l : Nat) (v w : BitVec inWidth),
      (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthXor)
          h l v) ^^^
        (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthXor)
          h l w) =
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidthXor)
          h l (v ^^^ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h l v w
    unfold holWordExtractWidth
    rw [holSetWidth_over_bitwise.1, holWordBits_over_bitwise.1]
  · intro h l v w
    unfold holWordExtractWidth
    rw [holSetWidth_over_bitwise.2.1, holWordBits_over_bitwise.2.1]
  · intro h l v w
    unfold holWordExtractWidth
    rw [holSetWidth_over_bitwise.2.2, holWordBits_over_bitwise.2.2]

/-- Original `WORD_SLICE_OVER_BITWISE` (`wordsScript.sml:2251`):
`(h '' l)` distributes over word bitwise and, or and xor. -/
-- Proof length: HOL 2 lines; Lean 18 proof lines (about 9x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SLICE_OVER_BITWISE" 2251
  (words_as_type_indexed_bitvec)]
theorem holWordSlice_over_bitwise {width : Nat} [NeZero width] :
    (∀ (h l : Nat) (v w : BitVec width),
      holWordSlice h l v &&& holWordSlice h l w = holWordSlice h l (v &&& w)) ∧
    (∀ (h l : Nat) (v w : BitVec width),
      holWordSlice h l v ||| holWordSlice h l w = holWordSlice h l (v ||| w)) ∧
    ∀ (h l : Nat) (v w : BitVec width),
      holWordSlice h l v ^^^ holWordSlice h l w = holWordSlice h l (v ^^^ w) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h l v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordSlice, getLsbD_holFcpWord, BitVec.getLsbD_and]
    simp [hi, Bool.and_assoc, Bool.and_left_comm]
  · intro h l v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordSlice, getLsbD_holFcpWord, BitVec.getLsbD_or]
    simp [hi]
    rw [Bool.and_or_distrib_left]
  · intro h l v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordSlice, getLsbD_holFcpWord, BitVec.getLsbD_xor]
    simp [hi]
    rw [Bool.and_xor_distrib_left]

/-- Original `WORD_BITS_MIN_HIGH` (`wordsScript.sml:2129`):
`dimindex - 1 < h ⇒ (h -- l) w = (dimindex - 1 -- l) w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_MIN_HIGH" 2129
  (words_as_type_indexed_bitvec)]
theorem holWordBits_min_high {width : Nat} [NeZero width] (w : BitVec width)
    (h l : Nat) (hh : width - 1 < h) :
    holWordBits h l w = holWordBits (width - 1) l w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord]
  have hmin : min h (width - 1) = width - 1 := Nat.min_eq_right (Nat.le_of_lt hh)
  simp [hi, hmin]

/-- Original `WORD_BITS_COMP_THM` (`wordsScript.sml:1969`):
`(h2 -- l2) ((h1 -- l1) w) = (MIN h1 (h2 + l1) -- l2 + l1) w`. -/
-- Proof length: HOL 3 lines; Lean 24 proof lines (about 8x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_COMP_THM" 1969
  (words_as_type_indexed_bitvec)]
theorem holWordBits_comp {width : Nat} [NeZero width]
    (h1 l1 h2 l2 : Nat) (w : BitVec width) :
    holWordBits h2 l2 (holWordBits h1 l1 w) =
      holWordBits (min h1 (h2 + l1)) (l2 + l1) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord]
  have hadd : i + l2 + l1 = i + (l2 + l1) := by omega
  have hcond : (i + l2 ≤ min h2 (width - 1) ∧
      i + (l2 + l1) ≤ min h1 (width - 1)) ↔
      i + (l2 + l1) ≤ min (min h1 (h2 + l1)) (width - 1) := by
    simp only [Nat.le_min]
    omega
  simp only [hi, decide_true, Bool.true_and, hadd]
  by_cases hlt : i + l2 < width
  · have hPQ : (decide (i + l2 ≤ min h2 (width - 1)) &&
        decide (i + (l2 + l1) ≤ min h1 (width - 1))) =
        decide (i + (l2 + l1) ≤ min (min h1 (h2 + l1)) (width - 1)) := by
      rw [← Bool.decide_and, decide_eq_decide]
      exact hcond
    have hlt' : decide (i + l2 < width) = true := by simp [hlt]
    rw [hlt', Bool.true_and, ← Bool.and_assoc, hPQ]
  · have hnot : ¬ (i + (l2 + l1) ≤
        min h1 (min (h2 + l1) (width - 1))) := by
      have hminle : min h1 (min (h2 + l1) (width - 1)) ≤ width - 1 :=
        Nat.le_trans (Nat.min_le_right _ _) (Nat.min_le_right _ _)
      omega
    simp [hlt, hnot]

/-- Original `WORD_BITS_EXTRACT` (`wordsScript.sml:1978`):
`(h -- l) w = ((h >< l) w : α word)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_EXTRACT" 1978
  (words_as_type_indexed_bitvec)]
theorem holWordBits_eq_extract {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) :
    holWordBits h l w =
      holWordExtractWidth (inWidth := width) (outWidth := width) h l w := by
  unfold holWordExtractWidth
  rw [BitVec.setWidth_eq]

/-- Original `WORD_BITS_LSR` (`wordsScript.sml:1984`):
`(h -- l) w >>> n = (h -- l + n) w`. -/
-- Proof length: HOL 2 lines; Lean 11 proof lines (about 5.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_LSR" 1984
  (words_as_type_indexed_bitvec)]
theorem holWordBits_lsr {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (n : Nat) :
    holWordBits h l w >>> n = holWordBits h (l + n) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_ushiftRight]
  by_cases hlt : n + i < width
  · have hiv : i < width := by omega
    have hadd : n + i + l = i + (l + n) := by omega
    simp [hi, hlt, hadd]
  · have hnot : ¬ (i + (l + n) ≤ min h (width - 1)) := by
      have hminle : min h (width - 1) ≤ width - 1 := Nat.min_le_right _ _
      omega
    simp [hi, hlt, hnot]

/-- Original `WORD_BITS_ZERO` (`wordsScript.sml:1991`):
`h < l ⇒ (h -- l) w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_ZERO" 1991
  (words_as_type_indexed_bitvec)]
theorem holWordBits_zero {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (hh : h < l) :
    holWordBits h l w = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord]
  have hnot : ¬ (i + l ≤ min h (width - 1)) := by
    have hminle : min h (width - 1) ≤ h := Nat.min_le_left _ _
    omega
  simp [hi, hnot]

/-- Original `WORD_BITS_ZERO2` (`wordsScript.sml:1998`):
`(h -- l) 0w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_ZERO2" 1998
  (words_as_type_indexed_bitvec)]
theorem holWordBits_zero2 {width : Nat} [NeZero width] (h l : Nat) :
    holWordBits h l (0 : BitVec width) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordBits, getLsbD_holFcpWord]
  simp [hi]

/-- Original `WORD_BITS_ZERO3` (`wordsScript.sml:2004`):
`dimindex (:α) ≤ l ⇒ (h -- l) w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_ZERO3" 2004
  (words_as_type_indexed_bitvec)]
theorem holWordBits_zero3 {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (hh : width ≤ l) :
    holWordBits h l w = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord]
  have hnot : ¬ (i + l ≤ min h (width - 1)) := by
    have hminle : min h (width - 1) ≤ width - 1 := Nat.min_le_right _ _
    omega
  simp [hi, hnot]

/-- Original `WORD_ALL_BITS` (`wordsScript.sml:2115`):
`dimindex - 1 ≤ h ⇒ (h -- 0) w = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ALL_BITS" 2115
  (words_as_type_indexed_bitvec)]
theorem holWordBits_all {width : Nat} [NeZero width] (w : BitVec width)
    (h : Nat) (hh : width - 1 ≤ h) :
    holWordBits h 0 w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord, Nat.add_zero]
  have hcond : i ≤ min h (width - 1) := Nat.le_min.mpr ⟨by omega, by omega⟩
  simp [hi, hcond]

/-- Original `EXTRACT_ALL_BITS` (`wordsScript.sml:2123`):
`dimindex - 1 ≤ h ⇒ ((h >< 0) w : β word) = w2w w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "EXTRACT_ALL_BITS" 2123
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_all {width : Nat} [NeZero width] {outWidth : Nat}
    [NeZero outWidth] (h : Nat) (w : BitVec width) (hh : width - 1 ≤ h) :
    holWordExtractWidth (inWidth := width) (outWidth := outWidth) h 0 w =
      w.setWidth outWidth := by
  unfold holWordExtractWidth
  rw [holWordBits_all w h hh]

/-- Original `WORD_SLICE_THM` (`wordsScript.sml:2049`):
`(h '' l) w = (h -- l) w << l`. -/
-- Proof length: HOL 1 line; Lean 11 proof lines (about 11x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SLICE_THM" 2049
  (words_as_type_indexed_bitvec)]
theorem holWordSlice_shift {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) :
    holWordSlice h l w = holWordBits h l w <<< l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordSlice, holWordBits, getLsbD_holFcpWord,
    BitVec.getLsbD_shiftLeft]
  by_cases hl : l ≤ i
  · have hsub : i - l + l = i := by omega
    have hiv : i - l < width := by omega
    have hnotlt : ¬ i < l := by omega
    simp [hi, hl, hiv, hnotlt, hsub]
  · have hlt : i < l := by omega
    simp [hi, hl, hlt]

/-- Original `WORD_SLICE_ZERO` (`wordsScript.sml:2055`):
`h < l ⇒ (h '' l) w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SLICE_ZERO" 2055
  (words_as_type_indexed_bitvec)]
theorem holWordSlice_zero {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) (hh : h < l) :
    holWordSlice h l w = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordSlice, getLsbD_holFcpWord]
  have hnot : ¬ (l ≤ i ∧ i ≤ min h (width - 1)) := by
    intro hc
    have hminle : min h (width - 1) ≤ h := Nat.min_le_left _ _
    omega
  simp [hi, hnot]

/-- Original `WORD_SLICE_ZERO2` (`wordsScript.sml:2062`):
`(h '' l) 0w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SLICE_ZERO2" 2062
  (words_as_type_indexed_bitvec)]
theorem holWordSlice_zero2 {width : Nat} [NeZero width] (l h : Nat) :
    holWordSlice h l (0 : BitVec width) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordSlice, getLsbD_holFcpWord]
  simp [hi]

/-- Original `WORD_SLICE_BITS_THM` (`wordsScript.sml:2065`):
`(h '' 0) w = (h -- 0) w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SLICE_BITS_THM" 2065
  (words_as_type_indexed_bitvec)]
theorem holWordSlice_bits {width : Nat} [NeZero width] (h : Nat)
    (w : BitVec width) :
    holWordSlice h 0 w = holWordBits h 0 w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [holWordSlice, holWordBits, hi]

/-- Original `WORD_BITS_SLICE_THM` (`wordsScript.sml:2070`):
`(h -- l) ((h '' l) w) = (h -- l) w`. -/
-- Proof length: HOL 2 lines; Lean 10 proof lines (about 5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_SLICE_THM" 2070
  (words_as_type_indexed_bitvec)]
theorem holWordBits_slice {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) :
    holWordBits h l (holWordSlice h l w) = holWordBits h l w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, holWordSlice, getLsbD_holFcpWord]
  by_cases hc : i + l ≤ min h (width - 1)
  · have hlt : i + l < width := by
      have hminle : min h (width - 1) ≤ width - 1 := Nat.min_le_right _ _
      omega
    have hle : l ≤ i + l := by omega
    simp [hi, hc, hlt, hle]
  · simp [hi, hc]

/-- Original `WORD_SLICE_COMP_THM` (`wordsScript.sml:2077`):
`l ≤ m ∧ m' = m + 1 ∧ m < h ⇒ (h '' m') w || (m '' l) w = (h '' l) w`. -/
-- Proof length: HOL 2 lines; Lean 24 proof lines (about 12x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SLICE_COMP_THM" 2077
  (words_as_type_indexed_bitvec)]
theorem holWordSlice_comp {width : Nat} [NeZero width] (h m' m l : Nat)
    (w : BitVec width) (hh : l ≤ m ∧ m' = m + 1 ∧ m < h) :
    holWordSlice h m' w ||| holWordSlice m l w = holWordSlice h l w := by
  obtain ⟨hlm, rfl, hmh⟩ := hh
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordSlice, getLsbD_holFcpWord, BitVec.getLsbD_or]
  simp only [hi, decide_true, Bool.true_and]
  have hcondProp : (m + 1 ≤ i ∧ i ≤ min h (width - 1)) ∨
      (l ≤ i ∧ i ≤ min m (width - 1)) ↔
      (l ≤ i ∧ i ≤ min h (width - 1)) := by
    constructor
    · rintro (⟨hmi, hhi⟩ | ⟨hli, hmi⟩)
      · exact ⟨by omega, hhi⟩
      · have hm := Nat.le_min.mp hmi
        exact ⟨hli, Nat.le_min.mpr ⟨by omega, hm.2⟩⟩
    · rintro ⟨hli, hhi⟩
      have hm := Nat.le_min.mp hhi
      by_cases hmi : m + 1 ≤ i
      · exact Or.inl ⟨hmi, hhi⟩
      · exact Or.inr ⟨hli, Nat.le_min.mpr ⟨by omega, hm.2⟩⟩
  have hPQ : (decide (m + 1 ≤ i ∧ i ≤ min h (width - 1)) ||
      decide (l ≤ i ∧ i ≤ min m (width - 1))) =
      decide (l ≤ i ∧ i ≤ min h (width - 1)) := by
    rw [← Bool.decide_or, decide_eq_decide]
    exact hcondProp
  rw [← Bool.and_or_distrib_right, hPQ]

private theorem holAligned_neg {width : Nat} [NeZero width] (p : Nat)
    (w : BitVec width) (h : holAligned p w = true) :
    holAligned p (-w) = true := by
  have h0 : holAligned p (0 : BitVec width) = true :=
    (holAligned_zero (widthA := width) (widthB := width)).1 p
  have hs := (alignedAddSub p (0 : BitVec width) w h).2
  have hzw : (0 : BitVec width) - w = -w := by simp
  rw [h0, hzw] at hs
  exact hs

private theorem holAligned_mul_pow_pair {width : Nat} [NeZero width] (p : Nat)
    (x : BitVec width) :
    holAligned p ((BitVec.ofNat width (2 ^ p) : BitVec width) * x) = true ∧
      holAligned p (-((BitVec.ofNat width (2 ^ p) : BitVec width) * x)) = true := by
  have hm := holAligned_mul_shift_one p x
  rw [holOne_shiftLeft_eq_ofNat] at hm
  exact ⟨hm, holAligned_neg p _ hm⟩

/-- Original `aligned_add_sub_123` (`alignmentScript.sml:491`): standard
    alignment lengths 1, 2 and 3. -/
-- Proof length: HOL 12 lines; Lean 37 proof lines + 9 helper lines (about 3.8x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_add_sub_123" 491
  (words_as_type_indexed_bitvec)]
theorem holAligned_add_sub_123 {width : Nat} [NeZero width] :
    (∀ (w x : BitVec width),
      (holAligned 1 (w + (2 : BitVec width) * x) = holAligned 1 w) ∧
      (holAligned 1 (w - (2 : BitVec width) * x) = holAligned 1 w)) ∧
    (∀ x : BitVec width,
      holAligned 1 ((2 : BitVec width) * x) = true ∧
      holAligned 1 (-(2 : BitVec width) * x) = true) ∧
    (∀ (w x : BitVec width),
      (holAligned 2 (w + (4 : BitVec width) * x) = holAligned 2 w) ∧
      (holAligned 2 (w - (4 : BitVec width) * x) = holAligned 2 w)) ∧
    (∀ x : BitVec width,
      holAligned 2 ((4 : BitVec width) * x) = true ∧
      holAligned 2 (-(4 : BitVec width) * x) = true) ∧
    (∀ (w x : BitVec width),
      (holAligned 3 (w + (8 : BitVec width) * x) = holAligned 3 w) ∧
      (holAligned 3 (w - (8 : BitVec width) * x) = holAligned 3 w)) ∧
    ∀ x : BitVec width,
      holAligned 3 ((8 : BitVec width) * x) = true ∧
      holAligned 3 (-(8 : BitVec width) * x) = true := by
  have hpow1 : ((1 : BitVec width) <<< 1) = (2 : BitVec width) := by
    rw [holOne_shiftLeft_eq_ofNat, show 2 ^ 1 = 2 by decide]
    rfl
  have hpow2 : ((1 : BitVec width) <<< 2) = (4 : BitVec width) := by
    rw [holOne_shiftLeft_eq_ofNat, show 2 ^ 2 = 4 by decide]
    rfl
  have hpow3 : ((1 : BitVec width) <<< 3) = (8 : BitVec width) := by
    rw [holOne_shiftLeft_eq_ofNat, show 2 ^ 3 = 8 by decide]
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro w x
    have hp := holAligned_add_sub_prod 1 w x
    rw [hpow1] at hp
    exact hp
  · intro x
    have hp := holAligned_mul_pow_pair 1 x
    rw [show (2 : Nat) ^ 1 = 2 by decide] at hp
    rw [BitVec.neg_mul]
    exact hp
  · intro w x
    have hp := holAligned_add_sub_prod 2 w x
    rw [hpow2] at hp
    exact hp
  · intro x
    have hp := holAligned_mul_pow_pair 2 x
    rw [show (2 : Nat) ^ 2 = 4 by decide] at hp
    rw [BitVec.neg_mul]
    exact hp
  · intro w x
    have hp := holAligned_add_sub_prod 3 w x
    rw [hpow3] at hp
    exact hp
  · intro x
    have hp := holAligned_mul_pow_pair 3 x
    rw [show (2 : Nat) ^ 3 = 8 by decide] at hp
    rw [BitVec.neg_mul]
    exact hp

/-- Exact HOL `bit_count_upto_is_zero` (`wordsScript.sml:5737-5738`):
`bit_count_upto n w = 0 ⇔ ∀ i. i < n ⇒ ¬ w ' i`. -/
-- Proof length: HOL 10 lines; Lean 25 proof lines (about 2.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "bit_count_upto_is_zero"
  (words_as_type_indexed_bitvec)]
theorem holBitCountUpto_eq_zero {width : Nat} [NeZero width] (n : Nat)
    (w : BitVec width) :
    holBitCountUpto n w = 0 ↔ ∀ i : Nat, i < n → ¬ (w.getLsbD i = true) := by
  induction n with
  | zero =>
      simp [holBitCountUpto, holSum]
  | succ m ih =>
      rw [holBitCountUpto] at ih ⊢
      rw [holSum]
      constructor
      · intro hsum i hi
        have hsplit := Nat.add_eq_zero_iff.mp hsum
        obtain ⟨hleft, hright⟩ := hsplit
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · exact ih.mp hleft i hlt
        · subst i
          cases hw : w.getLsbD m
          · simp [hw] at hright ⊢
          · simp [hw] at hright ⊢
      · intro h
        refine Nat.add_eq_zero_iff.mpr ⟨?_, ?_⟩
        · apply ih.mpr
          intro i hi
          exact h i (Nat.lt_trans hi (Nat.lt_succ_self m))
        · have hnot := h m (Nat.lt_succ_self m)
          cases hw : w.getLsbD m
          · simp [hw] at hnot ⊢
          · simp [hw] at hnot ⊢

/-- Original `bit_count_is_zero` (`wordsScript.sml:5752`):
`bit_count w = 0 ⇔ w = 0w`. -/
-- Proof length: HOL 1 line; Lean 15 proof lines (about 15x).
@[hol "HOL/src/n-bit/wordsScript.sml" "bit_count_is_zero" 5752
  (words_as_type_indexed_bitvec)]
theorem holBitCount_eq_zero {width : Nat} [NeZero width] (w : BitVec width) :
    holBitCount w = 0 ↔ w = 0 := by
  unfold holBitCount
  rw [holBitCountUpto_eq_zero]
  constructor
  · intro h
    apply BitVec.zero_iff_eq_false.mpr
    intro i
    by_cases hi : i < width
    · have hnot := h i hi
      cases hb : w.getLsbD i
      · rfl
      · exact False.elim (hnot hb)
    · exact BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt hi)
  · intro h i _hi
    rw [h]
    simp

private theorem holWordBits_zero_eq_mask {width : Nat} [NeZero width] (p : Nat)
    (hp : 0 < p) (w : BitVec width) :
    holWordBits (p - 1) 0 w =
      w &&& (BitVec.ofNat width (2 ^ p - 1) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord, Nat.add_zero,
    BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  have hmin : i ≤ min (p - 1) (width - 1) ↔ i < p := by omega
  have htest : (2 ^ p - 1).testBit i = decide (i < p) := Nat.testBit_two_pow_sub_one p i
  simp [hi, hmin, htest, Bool.and_comm]

/-- Original `aligned_extract` (`alignmentScript.sml:116`):
`aligned p w ⇔ p = 0 ∨ (p - 1 >< 0) w = 0w`. -/
-- Proof length: HOL 11 lines; Lean 21 proof lines + 7 helper lines (about 2.5x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_extract" 116
  (words_as_type_indexed_bitvec)]
theorem holAligned_iff_extract {width : Nat} [NeZero width] (p : Nat)
    (w : BitVec width) :
    holAligned p w = true ↔
      p = 0 ∨ holWordExtractWidth (inWidth := width) (outWidth := width)
        (p - 1) 0 w = 0 := by
  constructor
  · intro h
    by_cases hp : p = 0
    · exact Or.inl hp
    · right
      have hpos : 0 < p := Nat.pos_of_ne_zero hp
      have hbits := holWordBits_zero_eq_mask p hpos w
      have hzero : w &&& (BitVec.ofNat width (2 ^ p - 1) : BitVec width) = 0 :=
        (holAligned_and p w).mp h
      unfold holWordExtractWidth
      rw [BitVec.setWidth_eq, hbits, hzero]
  · intro h
    by_cases hp : p = 0
    · subst hp
      exact (holAligned_zero (widthA := width) (widthB := width)).2 w
    · have hpos : 0 < p := Nat.pos_of_ne_zero hp
      rcases h with hp0 | h0
      · exact False.elim (hp hp0)
      · unfold holWordExtractWidth at h0
        rw [BitVec.setWidth_eq, holWordBits_zero_eq_mask p hpos w] at h0
        exact (holAligned_and p w).mpr h0

/-- Original `aligned_bit_count_upto` (`alignmentScript.sml:165`):
`aligned p w ⇔ bit_count_upto (MIN (dimindex :'a) p) w = 0`. -/
-- Proof length: HOL 11 lines; Lean 30 proof lines (about 2.7x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_bit_count_upto" 165
  (words_as_type_indexed_bitvec)]
theorem holAligned_bitCountUpto {width : Nat} [NeZero width] (p : Nat)
    (w : BitVec width) :
    holAligned p w = true ↔ holBitCountUpto (min width p) w = 0 := by
  rw [holBitCountUpto_eq_zero]
  constructor
  · intro h i hi hbit
    have hmod : w.toNat % 2 ^ p = 0 := (holAligned_iff p w).mp h
    have hip : i < p := Nat.lt_of_lt_of_le hi (Nat.min_le_right width p)
    have hbit' : w.toNat.testBit i = true := hbit
    have hmodbit := congrArg (fun x => x.testBit i) hmod
    rw [Nat.testBit_mod_two_pow] at hmodbit
    simp [hip, hbit'] at hmodbit
  · intro h
    rw [holAligned_iff]
    by_cases hzero : w.toNat % 2 ^ p = 0
    · exact hzero
    · exfalso
      obtain ⟨i, hbit⟩ := Nat.exists_testBit_of_ne_zero hzero
      rw [Nat.testBit_mod_two_pow] at hbit
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbit
      obtain ⟨hip, hwi⟩ := hbit
      have hiw : i < width := by
        by_cases hge : i < width
        · exact hge
        · exfalso
          have hwi_false : w.toNat.testBit i = false := by
            apply Nat.testBit_lt_two_pow
            exact Nat.lt_of_lt_of_le w.isLt
              (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge))
          rw [hwi_false] at hwi
          exact Bool.false_ne_true hwi
      have himin : i < min width p := Nat.lt_min.mpr ⟨hiw, hip⟩
      exact h i himin hwi

/-- Original `align_sub` (`alignmentScript.sml:96`):
`align p w = if p = 0 then w else w - (p - 1 >< 0) w`. -/
-- Proof length: HOL 15 lines; Lean 49 proof lines + 7 helper lines (about 3.7x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "align_sub" 96
  (words_as_type_indexed_bitvec)]
theorem holAlign_eq_sub {width : Nat} [NeZero width] (p : Nat) (w : BitVec width) :
    holAlign p w =
      if p = 0 then w
      else w - holWordExtractWidth (inWidth := width) (outWidth := width)
        (p - 1) 0 w := by
  by_cases hp0 : p = 0
  · subst p
    simp only [↓reduceIte]
    exact holAlign_zero w
  · have hpos : 0 < p := Nat.pos_of_ne_zero hp0
    rw [ite_eq_right hp0]
    unfold holWordExtractWidth
    rw [BitVec.setWidth_eq]
    by_cases hpw : p ≤ width
    · rw [holWordBits_zero_eq_mask p hpos w]
      have hmask_toNat :
          (BitVec.ofNat width (2 ^ p - 1) : BitVec width).toNat = 2 ^ p - 1 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have hle : 2 ^ p ≤ 2 ^ width := Nat.pow_le_pow_right (by decide) hpw
        exact Nat.lt_of_lt_of_le
          (Nat.sub_lt (Nat.two_pow_pos p) (by decide : 0 < 1)) hle
      let mask : BitVec width := BitVec.ofNat width (2 ^ p - 1)
      have hlow_toNat : (w &&& mask).toNat = w.toNat % 2 ^ p := by
        rw [BitVec.toNat_and, hmask_toNat, Nat.and_two_pow_sub_one_eq_mod]
      have hlow_le : (w &&& mask) ≤ w := by
        rw [BitVec.le_def, hlow_toNat]
        exact Nat.mod_le _ _
      apply BitVec.eq_of_toNat_eq
      rw [holAlign_eq_div, BitVec.toNat_ofNat]
      have hle : w.toNat / 2 ^ p * 2 ^ p ≤ w.toNat := Nat.div_mul_le_self _ _
      rw [Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hle w.isLt)]
      rw [BitVec.toNat_sub_of_le hlow_le, hlow_toNat]
      have hdecomp := Nat.div_add_mod' w.toNat (2 ^ p)
      omega
    · have hwp : width < p := Nat.lt_of_not_le hpw
      have hext_eq : holWordBits (p - 1) 0 w = w := by
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        simp only [holWordBits, getLsbD_holFcpWord, Nat.add_zero]
        have hi_le : i ≤ min (p - 1) (width - 1) := by
          apply Nat.le_min.mpr
          constructor
          · omega
          · omega
        simp [hi, hi_le]
      rw [hext_eq, BitVec.sub_self]
      rw [holAlign_eq_div]
      have hdiv : w.toNat / 2 ^ p = 0 := by
        apply Nat.div_eq_of_lt
        have hpow : 2 ^ width ≤ 2 ^ p :=
          Nat.pow_le_pow_right (by decide) (Nat.le_of_lt hwp)
        omega
      rw [hdiv]
      simp

/-- Original `byte_aligned_add` (`alignmentScript.sml:469`): the sum of two
    byte-aligned words is byte-aligned. -/
@[hol "HOL/src/n-bit/alignmentScript.sml" "byte_aligned_add" 469
  (words_as_type_indexed_bitvec)]
theorem holByteAligned_add {width : Nat} [NeZero width] (x y : BitVec width)
    (h : holByteAligned x = true ∧ holByteAligned y = true) :
    holByteAligned (x + y) = true := by
  obtain ⟨hx, hy⟩ := h
  unfold holByteAligned at hx hy ⊢
  have hadd := (alignedAddSub (holLOG2 (width / 8)) x y hy).1
  rw [hadd, hx]

private theorem holAligned_ofNat_mul_two_pow {width : Nat} [NeZero width]
    (k z : Nat) :
    holAligned k (BitVec.ofNat width (2 ^ k * z) : BitVec width) = true := by
  exact holAligned_MOD_zero (2 ^ k * z) k (by
    rw [Nat.mul_comm (2 ^ k) z]
    exact Nat.mul_mod_left z (2 ^ k))

private theorem holAligned_add_sub_ofNat_mul {width : Nat} [NeZero width]
    (k z : Nat) (w : BitVec width) :
    (holAligned k (w + (BitVec.ofNat width (2 ^ k * z) : BitVec width)) =
      holAligned k w) ∧
    (holAligned k (w - (BitVec.ofNat width (2 ^ k * z) : BitVec width)) =
      holAligned k w) := by
  have hb : holAligned k (BitVec.ofNat width (2 ^ k * z) : BitVec width) = true :=
    holAligned_ofNat_mul_two_pow k z
  exact alignedAddSub k w _ hb

private theorem holOfNat_add_mul_two_pow {width : Nat} [NeZero width] (k z c : Nat) :
    (BitVec.ofNat width (2 ^ k * z + c) : BitVec width) =
      (BitVec.ofNat width c : BitVec width) +
        (BitVec.ofNat width (2 ^ k * z) : BitVec width) := by
  rw [holWordAdd_n2w, Nat.add_comm c (2 ^ k * z)]

private theorem holAligned_add_ofNat_mul_add {width : Nat} [NeZero width]
    (k z c : Nat) (y : BitVec width) :
    holAligned k (y + (BitVec.ofNat width (2 ^ k * z + c) : BitVec width)) =
      holAligned k (y + (BitVec.ofNat width c : BitVec width)) := by
  rw [holOfNat_add_mul_two_pow k z c, ← BitVec.add_assoc]
  exact (holAligned_add_sub_ofNat_mul k z
    (y + (BitVec.ofNat width c : BitVec width))).1

private theorem holAligned_sub_ofNat_mul_add {width : Nat} [NeZero width]
    (k z c : Nat) (y : BitVec width) :
    holAligned k (y - (BitVec.ofNat width (2 ^ k * z + c) : BitVec width)) =
      holAligned k (y - (BitVec.ofNat width c : BitVec width)) := by
  rw [holOfNat_add_mul_two_pow k z c]
  have hsub : y - ((BitVec.ofNat width c : BitVec width) +
      (BitVec.ofNat width (2 ^ k * z) : BitVec width)) =
      (y - (BitVec.ofNat width c : BitVec width)) -
        (BitVec.ofNat width (2 ^ k * z) : BitVec width) := by
    simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]
  rw [hsub]
  exact (holAligned_add_sub_ofNat_mul k z
    (y - (BitVec.ofNat width c : BitVec width))).2

private theorem holAligned_ofNat_eight_mul {width : Nat} [NeZero width] (z : Nat) :
    holAligned 3 (BitVec.ofNat width (8 * z) : BitVec width) = true := by
  simpa [show (2 : Nat) ^ 3 = 8 by decide] using
    holAligned_ofNat_mul_two_pow (width := width) 3 z

private theorem holAligned_ofNat_four_mul {width : Nat} [NeZero width] (z : Nat) :
    holAligned 2 (BitVec.ofNat width (4 * z) : BitVec width) = true := by
  simpa [show (2 : Nat) ^ 2 = 4 by decide] using
    holAligned_ofNat_mul_two_pow (width := width) 2 z

private theorem holAligned_ofNat_two_mul {width : Nat} [NeZero width] (z : Nat) :
    holAligned 1 (BitVec.ofNat width (2 * z) : BitVec width) = true := by
  simpa [show (2 : Nat) ^ 1 = 2 by decide] using
    holAligned_ofNat_mul_two_pow (width := width) 1 z

private theorem holAligned_neg_ofNat_eight_mul {width : Nat} [NeZero width] (z : Nat) :
    holAligned 3 (-(BitVec.ofNat width (8 * z) : BitVec width)) = true := by
  exact holAligned_neg 3 _ (holAligned_ofNat_eight_mul z)

private theorem holAligned_neg_ofNat_four_mul {width : Nat} [NeZero width] (z : Nat) :
    holAligned 2 (-(BitVec.ofNat width (4 * z) : BitVec width)) = true := by
  exact holAligned_neg 2 _ (holAligned_ofNat_four_mul z)

private theorem holAligned_neg_ofNat_two_mul {width : Nat} [NeZero width] (z : Nat) :
    holAligned 1 (-(BitVec.ofNat width (2 * z) : BitVec width)) = true := by
  exact holAligned_neg 1 _ (holAligned_ofNat_two_mul z)

private theorem holAligned_add_eight {width : Nat} [NeZero width]
    (z c : Nat) (y : BitVec width) :
    holAligned 3 (y + (BitVec.ofNat width (8 * z + c) : BitVec width)) =
      holAligned 3 (y + (BitVec.ofNat width c : BitVec width)) := by
  simpa [show (2 : Nat) ^ 3 = 8 by decide] using
    holAligned_add_ofNat_mul_add 3 z c y

private theorem holAligned_sub_eight {width : Nat} [NeZero width]
    (z c : Nat) (y : BitVec width) :
    holAligned 3 (y - (BitVec.ofNat width (8 * z + c) : BitVec width)) =
      holAligned 3 (y - (BitVec.ofNat width c : BitVec width)) := by
  simpa [show (2 : Nat) ^ 3 = 8 by decide] using
    holAligned_sub_ofNat_mul_add 3 z c y

private theorem holAligned_add_four {width : Nat} [NeZero width]
    (z c : Nat) (y : BitVec width) :
    holAligned 2 (y + (BitVec.ofNat width (4 * z + c) : BitVec width)) =
      holAligned 2 (y + (BitVec.ofNat width c : BitVec width)) := by
  simpa [show (2 : Nat) ^ 2 = 4 by decide] using
    holAligned_add_ofNat_mul_add 2 z c y

private theorem holAligned_sub_four {width : Nat} [NeZero width]
    (z c : Nat) (y : BitVec width) :
    holAligned 2 (y - (BitVec.ofNat width (4 * z + c) : BitVec width)) =
      holAligned 2 (y - (BitVec.ofNat width c : BitVec width)) := by
  simpa [show (2 : Nat) ^ 2 = 4 by decide] using
    holAligned_sub_ofNat_mul_add 2 z c y

private theorem holAligned_add_two {width : Nat} [NeZero width]
    (z c : Nat) (y : BitVec width) :
    holAligned 1 (y + (BitVec.ofNat width (2 * z + c) : BitVec width)) =
      holAligned 1 (y + (BitVec.ofNat width c : BitVec width)) := by
  simpa [show (2 : Nat) ^ 1 = 2 by decide] using
    holAligned_add_ofNat_mul_add 1 z c y

private theorem holAligned_sub_two {width : Nat} [NeZero width]
    (z c : Nat) (y : BitVec width) :
    holAligned 1 (y - (BitVec.ofNat width (2 * z + c) : BitVec width)) =
      holAligned 1 (y - (BitVec.ofNat width c : BitVec width)) := by
  simpa [show (2 : Nat) ^ 1 = 2 by decide] using
    holAligned_sub_ofNat_mul_add 1 z c y

/-- Original `aligned_numeric` (`alignmentScript.sml:529`): the standard
    alignment facts for numeral bit patterns, reduced by HOL's `bit_lem`
    (`NUMERAL` is the identity, `BIT1 n = 2 * n + 1`, `BIT2 n = 2 * n + 2`).
    Each conjunct keeps its own independent word dimension. The `num` values
    from `BIT1`/`BIT2` are written as the `bit_lem` arithmetic results
    (`8 * z + 7`, `4 * (z + 1) + 1`, and so on). The unused `f` binders of
    the HOL conjuncts whose body does not mention `f` are vacuous and omitted
    because HOL types are nonempty; every `x`, `y` and every used `f` keeps
    the HOL binder order. -/
-- Proof length: HOL 7 lines; Lean 71 proof lines + 46 helper lines (about 16.7x).
@[hol "HOL/src/n-bit/alignmentScript.sml" "aligned_numeric" 529
  (words_as_type_indexed_bitvec)]
theorem holAligned_numeric :
    (∀ {width : Nat} [NeZero width] (x : Nat),
      holAligned 3 (BitVec.ofNat width (8 * (x + 1)) : BitVec width) = true) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat),
      holAligned 2 (BitVec.ofNat width (4 * (x + 1)) : BitVec width) = true) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat),
      holAligned 1 (BitVec.ofNat width (2 * (x + 1)) : BitVec width) = true) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat),
      holAligned 3 (-(BitVec.ofNat width (8 * (x + 1)) : BitVec width)) = true) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat),
      holAligned 2 (-(BitVec.ofNat width (4 * (x + 1)) : BitVec width)) = true) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat),
      holAligned 1 (-(BitVec.ofNat width (2 * (x + 1)) : BitVec width)) = true) ∧
    (∀ {width : Nat} [NeZero width] {α : Type} (x : α) (y : BitVec width)
        (f : α → Nat),
      holAligned 3 (y + (BitVec.ofNat width (8 * f x + 7) : BitVec width)) =
        holAligned 3 (y + (7 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1) + 3) : BitVec width)) =
        holAligned 3 (y + (3 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1) + 1) : BitVec width)) =
        holAligned 3 (y + (1 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1) + 5) : BitVec width)) =
        holAligned 3 (y + (5 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1)) : BitVec width)) =
        holAligned 3 y) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1) + 4) : BitVec width)) =
        holAligned 3 (y + (4 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1) + 2) : BitVec width)) =
        holAligned 3 (y + (2 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y + (BitVec.ofNat width (8 * (x + 1) + 6) : BitVec width)) =
        holAligned 3 (y + (6 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] {α : Type} (x : α) (y : BitVec width)
        (f : α → Nat),
      holAligned 3 (y - (BitVec.ofNat width (8 * f x + 7) : BitVec width)) =
        holAligned 3 (y - (7 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1) + 3) : BitVec width)) =
        holAligned 3 (y - (3 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1) + 1) : BitVec width)) =
        holAligned 3 (y - (1 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1) + 5) : BitVec width)) =
        holAligned 3 (y - (5 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1)) : BitVec width)) =
        holAligned 3 y) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1) + 4) : BitVec width)) =
        holAligned 3 (y - (4 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1) + 2) : BitVec width)) =
        holAligned 3 (y - (2 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 3 (y - (BitVec.ofNat width (8 * (x + 1) + 6) : BitVec width)) =
        holAligned 3 (y - (6 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] {α : Type} (x : α) (y : BitVec width)
        (f : α → Nat),
      holAligned 2 (y + (BitVec.ofNat width (4 * f x + 3) : BitVec width)) =
        holAligned 2 (y + (3 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 2 (y + (BitVec.ofNat width (4 * (x + 1) + 1) : BitVec width)) =
        holAligned 2 (y + (1 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 2 (y + (BitVec.ofNat width (4 * (x + 1)) : BitVec width)) =
        holAligned 2 y) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 2 (y + (BitVec.ofNat width (4 * (x + 1) + 2) : BitVec width)) =
        holAligned 2 (y + (2 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] {α : Type} (x : α) (y : BitVec width)
        (f : α → Nat),
      holAligned 2 (y - (BitVec.ofNat width (4 * f x + 3) : BitVec width)) =
        holAligned 2 (y - (3 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 2 (y - (BitVec.ofNat width (4 * (x + 1) + 1) : BitVec width)) =
        holAligned 2 (y - (1 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 2 (y - (BitVec.ofNat width (4 * (x + 1)) : BitVec width)) =
        holAligned 2 y) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 2 (y - (BitVec.ofNat width (4 * (x + 1) + 2) : BitVec width)) =
        holAligned 2 (y - (2 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] {α : Type} (x : α) (y : BitVec width)
        (f : α → Nat),
      holAligned 1 (y + (BitVec.ofNat width (2 * f x + 1) : BitVec width)) =
        holAligned 1 (y + (1 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] {α : Type} (x : α) (y : BitVec width)
        (f : α → Nat),
      holAligned 1 (y - (BitVec.ofNat width (2 * f x + 1) : BitVec width)) =
        holAligned 1 (y - (1 : BitVec width))) ∧
    (∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 1 (y + (BitVec.ofNat width (2 * (x + 1)) : BitVec width)) =
        holAligned 1 y) ∧
    ∀ {width : Nat} [NeZero width] (x : Nat) (y : BitVec width),
      holAligned 1 (y - (BitVec.ofNat width (2 * (x + 1)) : BitVec width)) =
        holAligned 1 y := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro width _ x
    exact holAligned_ofNat_eight_mul (x + 1)
  · intro width _ x
    exact holAligned_ofNat_four_mul (x + 1)
  · intro width _ x
    exact holAligned_ofNat_two_mul (x + 1)
  · intro width _ x
    exact holAligned_neg_ofNat_eight_mul (x + 1)
  · intro width _ x
    exact holAligned_neg_ofNat_four_mul (x + 1)
  · intro width _ x
    exact holAligned_neg_ofNat_two_mul (x + 1)
  · intro width _ _ x y f
    exact holAligned_add_eight (f x) 7 y
  · intro width _ x y
    exact holAligned_add_eight (x + 1) 3 y
  · intro width _ x y
    exact holAligned_add_eight (x + 1) 1 y
  · intro width _ x y
    exact holAligned_add_eight (x + 1) 5 y
  · intro width _ x y
    simpa using holAligned_add_eight (x + 1) 0 y
  · intro width _ x y
    exact holAligned_add_eight (x + 1) 4 y
  · intro width _ x y
    exact holAligned_add_eight (x + 1) 2 y
  · intro width _ x y
    exact holAligned_add_eight (x + 1) 6 y
  · intro width _ _ x y f
    exact holAligned_sub_eight (f x) 7 y
  · intro width _ x y
    exact holAligned_sub_eight (x + 1) 3 y
  · intro width _ x y
    exact holAligned_sub_eight (x + 1) 1 y
  · intro width _ x y
    exact holAligned_sub_eight (x + 1) 5 y
  · intro width _ x y
    simpa using holAligned_sub_eight (x + 1) 0 y
  · intro width _ x y
    exact holAligned_sub_eight (x + 1) 4 y
  · intro width _ x y
    exact holAligned_sub_eight (x + 1) 2 y
  · intro width _ x y
    exact holAligned_sub_eight (x + 1) 6 y
  · intro width _ _ x y f
    exact holAligned_add_four (f x) 3 y
  · intro width _ x y
    exact holAligned_add_four (x + 1) 1 y
  · intro width _ x y
    simpa using holAligned_add_four (x + 1) 0 y
  · intro width _ x y
    exact holAligned_add_four (x + 1) 2 y
  · intro width _ _ x y f
    exact holAligned_sub_four (f x) 3 y
  · intro width _ x y
    exact holAligned_sub_four (x + 1) 1 y
  · intro width _ x y
    simpa using holAligned_sub_four (x + 1) 0 y
  · intro width _ x y
    exact holAligned_sub_four (x + 1) 2 y
  · intro width _ _ x y f
    exact holAligned_add_two (f x) 1 y
  · intro width _ _ x y f
    exact holAligned_sub_two (f x) 1 y
  · intro width _ x y
    simpa using holAligned_add_two (x + 1) 0 y
  · intro width _ x y
    simpa using holAligned_sub_two (x + 1) 0 y

/-- Original `w2n_w2w_le` (`wordsScript.sml:1837`): truncating a word does not
    increase its unsigned value. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_w2w_le" 1837
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_toNat_le {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (w : BitVec inWidth) :
    (w.setWidth outWidth : BitVec outWidth).toNat ≤ w.toNat := by
  rw [BitVec.toNat_setWidth]
  exact Nat.mod_le _ _

/-- Original `w2w_lt` (`wordsScript.sml:1852`):
    `w2n (w2w w) < dimword (:α)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_lt" 1852
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_toNat_lt {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (w : BitVec inWidth) :
    (w.setWidth outWidth : BitVec outWidth).toNat < 2 ^ inWidth := by
  have hle := holSetWidth_toNat_le (outWidth := outWidth) w
  exact Nat.lt_of_le_of_lt hle w.isLt

/-- Original `w2w_0` (`wordsScript.sml:1869`): `w2w 0w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_0" 1869
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_zero {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] :
    BitVec.setWidth outWidth (0 : BitVec inWidth) = (0 : BitVec outWidth) := by
  exact BitVec.setWidth_zero outWidth inWidth

/-- Original `WORD_w2w_EXTRACT` (`wordsScript.sml:1911`):
    `(w2w w):β word = (dimindex (:α) - 1 >< 0) w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_w2w_EXTRACT" 1911
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_extract {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (w : BitVec inWidth) :
    (w.setWidth outWidth : BitVec outWidth) =
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth)
        (inWidth - 1) 0 w := by
  unfold holWordExtractWidth
  rw [holWordBits_all w (inWidth - 1) (Nat.le_refl _)]

/-- Original `WORD_BIT_BITS` (`wordsScript.sml:1951`):
    `word_bit b w = ((b -- b) w = 1w)`. -/
-- Proof length: HOL 7 lines; Lean 46 proof lines (about 6.6x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BIT_BITS" 1951
  (words_as_type_indexed_bitvec)]
theorem holWordBit_eq_wordBits {width : Nat} [NeZero width] (b : Nat)
    (w : BitVec width) :
    holWordBit b w = decide (holWordBits b b w = 1) := by
  have hword : holWordBits b b w =
      if (decide (b ≤ width - 1) && w.getLsbD b) then 1 else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [holWordBits, getLsbD_holFcpWord, hi, decide_true, Bool.true_and]
    by_cases hb : b ≤ width - 1
    · by_cases hw : w.getLsbD b = true
      · have hcond : (decide (b ≤ width - 1) && w.getLsbD b) = true := by
          simp [hb, hw]
        rw [ite_eq_left hcond]
        by_cases hi0 : i = 0
        · subst i
          simp [hb, hw, Nat.pos_of_ne_zero (NeZero.ne width)]
        · have hpred : ¬ (i + b ≤ min b (width - 1)) := by omega
          simp [hi0, hpred, Nat.pos_of_ne_zero (NeZero.ne width)]
      · have hwfalse : w.getLsbD b = false := by
          cases h : w.getLsbD b
          · rfl
          · exact absurd h hw
        have hcond : ¬ ((decide (b ≤ width - 1) && w.getLsbD b) = true) := by
          simp [hb, hwfalse]
        rw [ite_eq_right hcond]
        simp [BitVec.getLsbD_zero]
        by_cases hi0 : i = 0
        · subst i
          simp [hb, hwfalse]
        · have hpred : ¬ (i + b ≤ min b (width - 1)) := by omega
          simp [hpred]
    · have hcond : ¬ ((decide (b ≤ width - 1) && w.getLsbD b) = true) := by
        simp [hb]
      rw [ite_eq_right hcond]
      simp [BitVec.getLsbD_zero]
      have hpred : ¬ (i + b ≤ min b (width - 1)) := by
        have hmin := Nat.min_le_right b (width - 1)
        omega
      simp [hpred]
  rw [hword]
  unfold holWordBit
  by_cases hcond : (decide (b ≤ width - 1) && w.getLsbD b) = true
  · simp [hcond]
  · have hfalse : (decide (b ≤ width - 1) && w.getLsbD b) = false := by
      cases h : decide (b ≤ width - 1) && w.getLsbD b
      · rfl
      · exact absurd h hcond
    rw [hfalse]
    simp [NeZero.ne width]

/-- Original `WORD_EXTRACT_ZERO` (`wordsScript.sml:2031`):
    `h < l ⇒ (h >< l) w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_ZERO" 2031
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_zero {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (h l : Nat) (w : BitVec inWidth)
    (hh : h < l) :
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h l w = 0 := by
  unfold holWordExtractWidth
  rw [holWordBits_zero h l w hh]
  exact BitVec.setWidth_zero outWidth inWidth

/-- Original `WORD_EXTRACT_ZERO2` (`wordsScript.sml:2037`):
    `(h >< l) 0w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_ZERO2" 2037
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_zero2 {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (h l : Nat) :
    (holWordExtractWidth h l (0 : BitVec inWidth) : BitVec outWidth) = 0 := by
  unfold holWordExtractWidth
  rw [holWordBits_zero2]
  exact BitVec.setWidth_zero outWidth inWidth

/-- Original `WORD_EXTRACT_ZERO3` (`wordsScript.sml:2043`):
    `dimindex (:α) ≤ l ⇒ (h >< l) w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_ZERO3" 2043
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_zero3 {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (h l : Nat) (w : BitVec inWidth)
    (hh : inWidth ≤ l) :
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h l w = 0 := by
  unfold holWordExtractWidth
  rw [holWordBits_zero3 h l w hh]
  exact BitVec.setWidth_zero outWidth inWidth

private theorem nat_lt_two_pow_of_testBit_false (n k : Nat)
    (h : ∀ i, k ≤ i → n.testBit i = false) : n < 2 ^ k := by
  induction k generalizing n with
  | zero =>
      have hn : n = 0 := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [h i (Nat.zero_le i), Nat.zero_testBit]
      subst hn
      exact Nat.one_pos
  | succ k ih =>
      have hdiv : n / 2 < 2 ^ k := by
        apply ih
        intro i hi
        rw [Nat.testBit_div_two]
        exact h (i + 1) (by omega)
      have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
      have hdecomp := Nat.div_add_mod n 2
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
      rw [hpow]
      omega

private theorem holBitVec_toNat_lt_two_pow {width : Nat} (x : BitVec width)
    (k : Nat) (h : ∀ i, i < width → k ≤ i → x.getLsbD i = false) :
    x.toNat < 2 ^ k := by
  apply nat_lt_two_pow_of_testBit_false x.toNat k
  intro i hi
  rw [BitVec.testBit_toNat]
  by_cases hiw : i < width
  · exact h i hiw hi
  · exact BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt hiw)

/-- Original `WORD_BITS_LT` (`wordsScript.sml:2010`):
    `w2n ((h -- l) w) < 2 ** (SUC h - l)`. -/
-- Proof length: HOL 8 lines; Lean 5 proof lines + 25 helper lines (about 3.75x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_LT" 2010
  (words_as_type_indexed_bitvec)]
theorem holWordBits_toNat_lt {width : Nat} [NeZero width] (h l : Nat)
    (w : BitVec width) :
    (holWordBits h l w).toNat < 2 ^ (Nat.succ h - l) := by
  apply holBitVec_toNat_lt_two_pow
  intro i hi hge
  simp only [holWordBits, getLsbD_holFcpWord]
  have hnot : ¬ (i + l ≤ min h (width - 1)) := by omega
  simp [hi, hnot]

/-- Original `WORD_EXTRACT_LT` (`wordsScript.sml:2023`):
    `w2n ((h >< l) w) < 2 ** (SUC h - l)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_LT" 2023
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_toNat_lt {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (h l : Nat) (w : BitVec inWidth) :
    (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h l w).toNat <
      2 ^ (Nat.succ h - l) := by
  unfold holWordExtractWidth
  rw [BitVec.toNat_setWidth]
  have hlt := holWordBits_toNat_lt h l w
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hlt

/-- Original `WORD_EXTRACT_MIN_HIGH` (`wordsScript.sml:2138`): high bounds on
    an extraction clamp to the input or output word dimension. -/
-- Proof length: HOL 5 lines; Lean 21 proof lines (about 4.2x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_MIN_HIGH" 2138
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_min_high {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] :
    (∀ (h l : Nat) (w : BitVec inWidth),
      inWidth ≤ outWidth + l ∧ inWidth ≤ h →
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h l w =
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth)
          (inWidth - 1) l w) ∧
    ∀ (h l : Nat) (w : BitVec inWidth),
      outWidth + l < inWidth ∧ outWidth + l ≤ h →
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h l w =
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth)
          (outWidth + l - 1) l w := by
  constructor
  · intro h l w hh
    obtain ⟨_, hin⟩ := hh
    unfold holWordExtractWidth
    rw [holWordBits_min_high w h l (by
      have hpos : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
      omega)]
  · intro h l w hh
    obtain ⟨hlt, hreach⟩ := hh
    unfold holWordExtractWidth
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      holWordBits, getLsbD_holFcpWord]
    have hleft1 : i + l ≤ h := by omega
    have hbound : i + l ≤ inWidth - 1 := by omega
    have hright1 : i + l ≤ outWidth + l - 1 := by omega
    have hl : i + l ≤ min h (inWidth - 1) := Nat.le_min.mpr ⟨hleft1, hbound⟩
    have hr : i + l ≤ min (outWidth + l - 1) (inWidth - 1) :=
      Nat.le_min.mpr ⟨hright1, hbound⟩
    simp [hl, hr]

/-- Original `WORD_EXTRACT_COMP_THM` (`wordsScript.sml:2086`): nested
    extractions compose with the clamped high bound. -/
-- Proof length: HOL 14 lines; Lean 53 proof lines (about 3.8x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_COMP_THM" 2086
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_comp {inWidth : Nat} {midWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero midWidth] [NeZero outWidth]
    (w : BitVec inWidth) (h l m n : Nat) :
    holWordExtractWidth (inWidth := midWidth) (outWidth := outWidth) h l
      (holWordExtractWidth (inWidth := inWidth) (outWidth := midWidth) m n w) =
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth)
      (min m (min (h + n) (min (inWidth - 1) (midWidth + n - 1)))) (l + n) w := by
  unfold holWordExtractWidth
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    holWordBits, getLsbD_holFcpWord]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨_hmid, hhl, _hmid2, hin, hm, hw⟩
    have hhl_h := (Nat.le_min.mp hhl).1
    have hhl_mid := (Nat.le_min.mp hhl).2
    have hm' : i + (l + n) ≤ min m (inWidth - 1) := by
      simpa [show i + (l + n) = i + l + n by omega] using hm
    have hm_m := (Nat.le_min.mp hm').1
    have hm_in := (Nat.le_min.mp hm').2
    have hidx : i + (l + n) = i + l + n := by omega
    refine ⟨by omega, ?_, ?_⟩
    · apply Nat.le_min.mpr
      constructor
      · apply Nat.le_min.mpr
        constructor
        · exact hm_m
        · apply Nat.le_min.mpr
          constructor
          · omega
          · apply Nat.le_min.mpr
            constructor
            · exact hm_in
            · omega
      · exact hm_in
    · rw [hidx]
      exact hw
  · rintro ⟨_hin, hle, hw⟩
    have hle_min := Nat.le_min.mp hle
    have hM := hle_min.1
    have hb : i + (l + n) ≤ inWidth - 1 := hle_min.2
    have hM_m := Nat.le_min.mp hM
    have hm : i + (l + n) ≤ m := hM_m.1
    have hrest_h := Nat.le_min.mp hM_m.2
    have hhn : i + (l + n) ≤ h + n := hrest_h.1
    have hmidb : i + (l + n) ≤ midWidth + n - 1 :=
      (Nat.le_min.mp hrest_h.2).2
    have hmpos : 0 < midWidth := Nat.pos_of_ne_zero (NeZero.ne midWidth)
    have hnpred : i + l + n ≤ m := by omega
    have hbpred : i + l + n ≤ inWidth - 1 := by omega
    have hml : i + l ≤ min h (midWidth - 1) := by
      apply Nat.le_min.mpr
      constructor
      · omega
      · omega
    refine ⟨by omega, hml, by omega, by omega, ?_, ?_⟩
    · exact Nat.le_min.mpr ⟨hnpred, hbpred⟩
    · simpa [show i + (l + n) = i + l + n by omega] using hw

/-- Original `w2n_11` (`wordsScript.sml:972`): word equality is `w2n`
    equality. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_11" 972
  (words_as_type_indexed_bitvec)]
theorem holW2n_inj {width : Nat} [NeZero width] (v w : BitVec width) :
    v.toNat = w.toNat ↔ v = w := by
  constructor
  · exact BitVec.eq_of_toNat_eq
  · rintro rfl
    rfl

/-- Original `w2n_lt` (`wordsScript.sml:978`):
    `w2n w < dimword (:α)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_lt" 978
  (words_as_type_indexed_bitvec)]
theorem holW2n_lt_dimword {width : Nat} [NeZero width] (w : BitVec width) :
    w.toNat < 2 ^ width :=
  w.isLt

/-- Original `word_0_n2w` (`wordsScript.sml:984`): `w2n 0w = 0`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_0_n2w" 984
  (words_as_type_indexed_bitvec)]
theorem holW2n_zero_word {width : Nat} [NeZero width] :
    (0 : BitVec width).toNat = 0 :=
  BitVec.toNat_zero

/-- Original `word_1_n2w` (`wordsScript.sml:989`): `w2n 1w = 1`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_1_n2w" 989
  (words_as_type_indexed_bitvec)]
theorem holW2n_one_word {width : Nat} [NeZero width] :
    (1 : BitVec width).toNat = 1 :=
  BitVec.toNat_one (Nat.pos_of_ne_zero (NeZero.ne width))

/-- Original `w2n_eq_0` (`wordsScript.sml:994`): `w2n w = 0` iff `w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_eq_0" 994
  (words_as_type_indexed_bitvec)]
theorem holW2n_eq_zero {width : Nat} [NeZero width] (w : BitVec width) :
    w.toNat = 0 ↔ w = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simp [h]
  · rintro rfl
    exact BitVec.toNat_zero

/-- Original `word_0` (`wordsScript.sml:1241`): every in-range bit of `0w`
    is false. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_0" 1241
  (words_as_type_indexed_bitvec)]
theorem holWord_zero_bits {width : Nat} [NeZero width] (i : Nat)
    (_hi : i < width) :
    ¬ ((0 : BitVec width).getLsbD i = true) := by
  simp

/-- Original `word_eq_0` (`wordsScript.sml:1247`): a word is zero iff all its
    bits are false. -/
-- Proof length: HOL 1 line; Lean 13 proof lines (about 13x).
@[hol "HOL/src/n-bit/wordsScript.sml" "word_eq_0" 1247
  (words_as_type_indexed_bitvec)]
theorem holWord_eq_zero {width : Nat} [NeZero width] (w : BitVec width) :
    w = 0 ↔ ∀ i : Nat, i < width → ¬ (w.getLsbD i = true) := by
  constructor
  · intro hw i hi
    subst hw
    exact holWord_zero_bits i hi
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hfalse : w.getLsbD i = false := by
      cases hbit : w.getLsbD i
      · rfl
      · exact absurd hbit (h i hi)
    rw [hfalse]
    exact (BitVec.getLsbD_zero (w := width) (i := i)).symm

/-- Original `word_bit` (`wordsScript.sml:1668`): an in-range bit `w ' b`
    equals `word_bit b w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit" 1668
  (words_as_type_indexed_bitvec)]
theorem holWordGetLsbD_eq_wordBit {width : Nat} [NeZero width]
    (w : BitVec width) (b : Nat) (hb : b < width) :
    w.getLsbD b = holWordBit b w := by
  unfold holWordBit
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hle : b ≤ width - 1 := by omega
  simp [hb, hle]

/-- Original `word_bit_n2w` (`wordsScript.sml:1690`):
    `word_bit b (n2w n) ⇔ b ≤ ^HB ∧ BIT b n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_n2w" 1690
  (words_as_type_indexed_bitvec)]
theorem holWordBit_n2w {width : Nat} [NeZero width] (b n : Nat) :
    holWordBit b (BitVec.ofNat width n : BitVec width) =
      (decide (b ≤ width - 1) && holBit b n) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  unfold holWordBit holBit
  rw [BitVec.getLsbD_ofNat]
  by_cases hb : b ≤ width - 1
  · have hlt : b < width := by omega
    simp [hb, hlt]
  · have hlt : ¬ b < width := by omega
    simp [hb, hlt]

/-- Original `WORD_EQ` (`wordsScript.sml:1919`): two words are equal iff all
    in-range `word_bit` values agree. -/
-- Proof length: HOL 1 line; Lean 18 proof lines (about 18x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ" 1919
  (words_as_type_indexed_bitvec)]
theorem holWordEq_bits {width : Nat} [NeZero width] (v w : BitVec width) :
    (∀ x : Nat, x < width → holWordBit x v = holWordBit x w) ↔ v = w := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbits := h i hi
    have hle : i ≤ width - 1 := by omega
    have hvi : holWordBit i v = v.getLsbD i := by
      unfold holWordBit
      simp [hi, hle]
    have hwi : holWordBit i w = w.getLsbD i := by
      unfold holWordBit
      simp [hi, hle]
    rw [hvi, hwi] at hbits
    exact hbits
  · rintro rfl
    intro x _hx
    rfl

private theorem bitVec_add_sub_self_left {width : Nat} (v w : BitVec width) :
    (v + w) - v = w := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.add_comm w (-v),
    ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]

private theorem bitVec_add_eq_add_left_iff {width : Nat} (v w x : BitVec width) :
    (v + w = v + x) ↔ w = x := by
  constructor
  · intro h
    have h' := congrArg (fun z => z - v) h
    rw [bitVec_add_sub_self_left v w, bitVec_add_sub_self_left v x] at h'
    exact h'
  · rintro rfl
    rfl

/-- Original `WORD_ADD_0` (`wordsScript.sml:2955`):
    `(∀w. w + 0w = w) ∧ (∀w. 0w + w = w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_0" 2955
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_zero {width : Nat} [NeZero width] :
    (∀ w : BitVec width, w + (0 : BitVec width) = w) ∧
      ∀ w : BitVec width, (0 : BitVec width) + w = w := by
  constructor
  · intro w
    exact BitVec.add_zero w
  · intro w
    exact BitVec.zero_add w

/-- Original `WORD_ADD_ASSOC` (`wordsScript.sml:2961`):
    `v + (w + x) = v + w + x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_ASSOC" 2961
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_assoc {width : Nat} [NeZero width] (v w x : BitVec width) :
    v + (w + x) = v + w + x :=
  (BitVec.add_assoc v w x).symm

/-- Original `WORD_MULT_ASSOC` (`wordsScript.sml:2966`):
    `v * (w * x) = v * w * x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MULT_ASSOC" 2966
  (words_as_type_indexed_bitvec)]
theorem holWordMul_assoc {width : Nat} [NeZero width] (v w x : BitVec width) :
    v * (w * x) = v * w * x :=
  (BitVec.mul_assoc v w x).symm

/-- Original `WORD_ADD_COMM` (`wordsScript.sml:2972`): `v + w = w + v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_COMM" 2972
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_comm {width : Nat} [NeZero width] (v w : BitVec width) :
    v + w = w + v :=
  BitVec.add_comm v w

/-- Original `WORD_MULT_COMM` (`wordsScript.sml:2977`): `v * w = w * v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MULT_COMM" 2977
  (words_as_type_indexed_bitvec)]
theorem holWordMul_comm {width : Nat} [NeZero width] (v w : BitVec width) :
    v * w = w * v :=
  BitVec.mul_comm v w

/-- Original `WORD_MULT_CLAUSES` (`wordsScript.sml:2982`): the zero, one and
    successor multiplication clauses. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MULT_CLAUSES" 2982
  (words_as_type_indexed_bitvec)]
theorem holWordMul_clauses {width : Nat} [NeZero width] (v w : BitVec width) :
    ((0 : BitVec width) * v = 0) ∧ (v * (0 : BitVec width) = 0) ∧
    ((1 : BitVec width) * v = v) ∧ (v * (1 : BitVec width) = v) ∧
    ((v + (1 : BitVec width)) * w = v * w + w) ∧
      (v * (w + (1 : BitVec width)) = v + v * w) := by
  simp [BitVec.add_mul, BitVec.mul_add, BitVec.mul_one, BitVec.one_mul,
    BitVec.zero_mul, BitVec.mul_zero]
  rw [BitVec.add_comm (v * w) v]

/-- Original `WORD_LEFT_ADD_DISTRIB` (`wordsScript.sml:2991`):
    `v * (w + x) = v * w + v * x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LEFT_ADD_DISTRIB" 2991
  (words_as_type_indexed_bitvec)]
theorem holWordMul_add {width : Nat} [NeZero width] (v w x : BitVec width) :
    v * (w + x) = v * w + v * x :=
  BitVec.mul_add

/-- Original `WORD_RIGHT_ADD_DISTRIB` (`wordsScript.sml:2996`):
    `(v + w) * x = v * x + w * x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_RIGHT_ADD_DISTRIB" 2996
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_mul {width : Nat} [NeZero width] (v w x : BitVec width) :
    (v + w) * x = v * x + w * x :=
  BitVec.add_mul

/-- Original `WORD_ADD_SUB_ASSOC` (`wordsScript.sml:3001`):
    `v + w - x = v + (w - x)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_SUB_ASSOC" 3001
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_sub_assoc {width : Nat} [NeZero width] (v w x : BitVec width) :
    v + w - x = v + (w - x) := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  exact BitVec.add_assoc v w (-x)

/-- Original `WORD_ADD_SUB_SYM` (`wordsScript.sml:3006`):
    `v + w - x = v - x + w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_SUB_SYM" 3006
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_sub_sym {width : Nat} [NeZero width] (v w x : BitVec width) :
    v + w - x = v - x + w := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc,
    BitVec.add_comm w (-x), ← BitVec.add_assoc]

/-- Original `WORD_ADD_LINV` (`wordsScript.sml:3011`): `-w + w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_LINV" 3011
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_left_neg {width : Nat} [NeZero width] (w : BitVec width) :
    -w + w = 0 :=
  BitVec.add_left_neg w

/-- Original `WORD_ADD_RINV` (`wordsScript.sml:3023`): `w + -w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_RINV" 3023
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_right_neg {width : Nat} [NeZero width] (w : BitVec width) :
    w + -w = 0 :=
  BitVec.add_right_neg w

/-- Original `WORD_SUB_REFL` (`wordsScript.sml:3029`): `w - w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_REFL" 3029
  (words_as_type_indexed_bitvec)]
theorem holWordSub_self {width : Nat} [NeZero width] (w : BitVec width) :
    w - w = 0 :=
  BitVec.sub_self w

/-- Original `WORD_SUB_ADD2` (`wordsScript.sml:3035`): `v + (w - v) = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_ADD2" 3035
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_sub_self {width : Nat} [NeZero width] (v w : BitVec width) :
    v + (w - v) = w := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm w (-v), ← BitVec.add_assoc,
    BitVec.add_right_neg, BitVec.zero_add]

/-- Original `WORD_ADD_SUB` (`wordsScript.sml:3042`): `v + w - w = v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_SUB" 3042
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_sub_cancel {width : Nat} [NeZero width] (v w : BitVec width) :
    v + w - w = v :=
  BitVec.add_sub_cancel v w

/-- Original `WORD_SUB_ADD` (`wordsScript.sml:3048`): `v - w + w = v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_ADD" 3048
  (words_as_type_indexed_bitvec)]
theorem holWordSub_add_cancel {width : Nat} [NeZero width] (v w : BitVec width) :
    v - w + w = v :=
  BitVec.sub_add_cancel v w

/-- Original `WORD_ADD_EQ_SUB` (`wordsScript.sml:3051`):
    `v + w = x ⇔ v = x - w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_EQ_SUB" 3051
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_eq_sub {width : Nat} [NeZero width] (v w x : BitVec width) :
    v + w = x ↔ v = x - w :=
  BitVec.eq_sub_iff_add_eq.symm

/-- Original `WORD_ADD_INV_0_EQ` (`wordsScript.sml:3057`):
    `v + w = v ⇔ w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_INV_0_EQ" 3057
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_eq_self {width : Nat} [NeZero width] (v w : BitVec width) :
    v + w = v ↔ w = 0 := by
  simp

/-- Original `WORD_EQ_ADD_LCANCEL` (`wordsScript.sml:3064`):
    `v + w = v + x ⇔ w = x`. -/
-- Proof length: HOL 2 lines; Lean 1 proof line + 9 helper lines (about 5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ_ADD_LCANCEL" 3064
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_left_cancel {width : Nat} [NeZero width]
    (v w x : BitVec width) :
    v + w = v + x ↔ w = x :=
  bitVec_add_eq_add_left_iff v w x

/-- Original `WORD_EQ_ADD_RCANCEL` (`wordsScript.sml:3071`):
    `v + w = x + w ⇔ v = x`. -/
-- Proof length: HOL 1 line; Lean 2 proof lines + 9 helper lines (about 11x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ_ADD_RCANCEL" 3071
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_right_cancel {width : Nat} [NeZero width]
    (v w x : BitVec width) :
    v + w = x + w ↔ v = x := by
  rw [BitVec.add_comm v w, BitVec.add_comm x w]
  exact bitVec_add_eq_add_left_iff w v x

/-- Original `WORD_NEG_0` (`wordsScript.sml:3091`): `-0w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_0" 3091
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_zero {width : Nat} [NeZero width] :
    -(0 : BitVec width) = 0 := by
  simp

/-- Original `WORD_NEG_ADD` (`wordsScript.sml:3097`):
    `-(v + w) = -v + -w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_ADD" 3097
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_add {width : Nat} [NeZero width] (v w : BitVec width) :
    -(v + w) = -v + -w := by
  rw [BitVec.neg_add, BitVec.sub_eq_add_neg]

/-- Original `WORD_NEG_NEG` (`wordsScript.sml:3108`): `- -w = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_NEG" 3108
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_neg {width : Nat} [NeZero width] (w : BitVec width) :
    -(-w) = w :=
  BitVec.neg_neg

/-- Original `WORD_SUB_RNEG` (`wordsScript.sml:3120`): `v - -w = v + w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_RNEG" 3120
  (words_as_type_indexed_bitvec)]
theorem holWordSub_neg {width : Nat} [NeZero width] (v w : BitVec width) :
    v - -w = v + w := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_neg]

/-- Original `WORD_SUB_SUB` (`wordsScript.sml:3124`):
    `v - (w - x) = v + x - w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_SUB" 3124
  (words_as_type_indexed_bitvec)]
theorem holWordSub_sub {width : Nat} [NeZero width] (v w x : BitVec width) :
    v - (w - x) = v + x - w := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg,
    BitVec.add_assoc]
  rw [BitVec.add_comm (-w) x]

/-- Original `WORD_SUB_SUB2` (`wordsScript.sml:3131`):
    `v - (v - w) = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_SUB2" 3131
  (words_as_type_indexed_bitvec)]
theorem holWordSub_sub2 {width : Nat} [NeZero width] (v w : BitVec width) :
    v - (v - w) = w := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.neg_neg, ← BitVec.add_assoc,
    BitVec.add_right_neg, BitVec.zero_add]

/-- Original `WORD_EQ_SUB_LADD` (`wordsScript.sml:3136`):
    `v = w - x ⇔ v + x = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ_SUB_LADD" 3136
  (words_as_type_indexed_bitvec)]
theorem holWordEq_sub_ladd {width : Nat} [NeZero width] (v w x : BitVec width) :
    v = w - x ↔ v + x = w :=
  BitVec.eq_sub_iff_add_eq

/-- Original `WORD_EQ_SUB_RADD` (`wordsScript.sml:3143`):
    `v - w = x ⇔ v = x + w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ_SUB_RADD" 3143
  (words_as_type_indexed_bitvec)]
theorem holWordEq_sub_radd {width : Nat} [NeZero width] (v w x : BitVec width) :
    v - w = x ↔ v = x + w :=
  BitVec.sub_eq_iff_eq_add

/-- Original `WORD_EQ_SUB_ZERO` (`wordsScript.sml:3149`):
    `v - w = 0w ⇔ v = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ_SUB_ZERO" 3149
  (words_as_type_indexed_bitvec)]
theorem holWordEq_sub_zero {width : Nat} [NeZero width] (w v : BitVec width) :
    v - w = 0 ↔ v = w := by
  simp [BitVec.sub_eq_iff_eq_add]

/-- Original `WORD_LCANCEL_SUB` (`wordsScript.sml:3153`):
    `v - w = x - w ⇔ v = x`. -/
-- Proof length: HOL 1 line; Lean 3 proof lines + 9 helper lines (about 12x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LCANCEL_SUB" 3153
  (words_as_type_indexed_bitvec)]
theorem holWordSub_left_cancel {width : Nat} [NeZero width]
    (v w x : BitVec width) :
    v - w = x - w ↔ v = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  rw [BitVec.add_comm v (-w), BitVec.add_comm x (-w)]
  exact bitVec_add_eq_add_left_iff (-w) v x

/-- Original `WORD_RCANCEL_SUB` (`wordsScript.sml:3159`):
    `v - w = v - x ⇔ w = x`. -/
-- Proof length: HOL 2 lines; Lean 8 proof lines + 9 helper lines (about 8.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_RCANCEL_SUB" 3159
  (words_as_type_indexed_bitvec)]
theorem holWordSub_right_cancel {width : Nat} [NeZero width]
    (v w x : BitVec width) :
    v - w = v - x ↔ w = x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
  constructor
  · intro h
    have h' := (bitVec_add_eq_add_left_iff v (-w) (-x)).mp h
    rw [BitVec.neg_eq_iff_eq_neg, BitVec.neg_neg] at h'
    exact h'
  · intro h
    rw [h]

/-- Original `WORD_SUB_PLUS` (`wordsScript.sml:3166`):
    `v - (w + x) = v - w - x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_PLUS" 3166
  (words_as_type_indexed_bitvec)]
theorem holWordSub_plus {width : Nat} [NeZero width] (v w x : BitVec width) :
    v - (w + x) = v - w - x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.add_assoc]

/-- Original `WORD_SUB_LZERO` (`wordsScript.sml:3172`): `0w - w = -w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_LZERO" 3172
  (words_as_type_indexed_bitvec)]
theorem holWordSub_zero_left {width : Nat} [NeZero width] (w : BitVec width) :
    (0 : BitVec width) - w = -w :=
  BitVec.zero_sub w

/-- Original `WORD_SUB_RZERO` (`wordsScript.sml:3178`): `w - 0w = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_RZERO" 3178
  (words_as_type_indexed_bitvec)]
theorem holWordSub_zero_right {width : Nat} [NeZero width] (w : BitVec width) :
    w - (0 : BitVec width) = w :=
  BitVec.sub_zero w

/-- Original `WORD_ADD_LID_UNIQ` (`wordsScript.sml:3182`):
    `v + w = w ⇔ v = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_LID_UNIQ" 3182
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_eq_right_zero {width : Nat} [NeZero width]
    (v w : BitVec width) :
    v + w = w ↔ v = 0 := by
  rw [BitVec.add_comm v w]
  exact holWordAdd_eq_self w v

/-- Original `WORD_ADD_RID_UNIQ` (`wordsScript.sml:3186`):
    `v + w = v ⇔ w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_RID_UNIQ" 3186
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_eq_left_zero {width : Nat} [NeZero width]
    (v w : BitVec width) :
    v + w = v ↔ w = 0 :=
  holWordAdd_eq_self v w

/-- Original `WORD_SUM_ZERO` (`wordsScript.sml:3190`):
    `a + b = 0w ⇔ a = -b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUM_ZERO" 3190
  (words_as_type_indexed_bitvec)]
theorem holWordSum_zero {width : Nat} [NeZero width] (a b : BitVec width) :
    a + b = 0 ↔ a = -b := by
  rw [← BitVec.zero_sub b]
  exact BitVec.eq_sub_iff_add_eq.symm

/-- Original `WORD_EQ_NEG` (`wordsScript.sml:3207`):
    `-v = -w ⇔ v = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EQ_NEG" 3207
  (words_as_type_indexed_bitvec)]
theorem holWordEq_neg {width : Nat} [NeZero width] (v w : BitVec width) :
    -v = -w ↔ v = w := by
  rw [BitVec.neg_eq_iff_eq_neg, BitVec.neg_neg]

/-- Original `WORD_NEG_EQ` (`wordsScript.sml:3213`):
    `-v = w ⇔ v = -w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_EQ" 3213
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_eq {width : Nat} [NeZero width] (w v : BitVec width) :
    -v = w ↔ v = -w :=
  BitVec.neg_eq_iff_eq_neg

/-- Original `WORD_NEG_EQ_0` (`wordsScript.sml:3216`):
    `-v = 0w ⇔ v = 0w` (HOL free `v` generalized as an explicit binder). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_EQ_0" 3216
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_eq_zero {width : Nat} [NeZero width] (v : BitVec width) :
    -v = 0 ↔ v = 0 := by
  simp [BitVec.neg_eq_iff_eq_neg]

/-- Original `WORD_SUB_LNEG` (`wordsScript.sml:3117`):
    `-v - w = -(v + w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_LNEG" 3117
  (words_as_type_indexed_bitvec)]
theorem holWordSub_neg_add {width : Nat} [NeZero width] (v w : BitVec width) :
    -v - w = -(v + w) :=
  (BitVec.neg_add (x := v) (y := w)).symm

/-- Original `WORD_ADD_SUB2` (`wordsScript.sml:3196`): `w + v - w = v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_SUB2" 3196
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_sub_self_left {width : Nat} [NeZero width] (v w : BitVec width) :
    w + v - w = v :=
  bitVec_add_sub_self_left w v

/-- Original `WORD_ADD_SUB3` (`wordsScript.sml:3199`): `v - (v + x) = -x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_SUB3" 3199
  (words_as_type_indexed_bitvec)]
theorem holWordSub_add_self {width : Nat} [NeZero width] (v x : BitVec width) :
    v - (v + x) = -x := by
  rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
    ← BitVec.add_assoc, BitVec.add_right_neg, BitVec.zero_add]

/-- Original `WORD_SUB_SUB3` (`wordsScript.sml:3203`): `v - w - v = -w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_SUB3" 3203
  (words_as_type_indexed_bitvec)]
theorem holWordSub_sub_sub {width : Nat} [NeZero width] (w v : BitVec width) :
    v - w - v = -w := by
  simp only [BitVec.sub_eq_add_neg]
  rw [BitVec.add_assoc, BitVec.add_comm (-w) (-v), ← BitVec.add_assoc,
    BitVec.add_right_neg, BitVec.zero_add]

/-- Original `WORD_SUB_NEG` (`wordsScript.sml:3222`): `-v - -w = w - v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_NEG" 3222
  (words_as_type_indexed_bitvec)]
theorem holWordSub_neg_neg {width : Nat} [NeZero width] (v w : BitVec width) :
    -v - -w = w - v := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_neg,
    BitVec.add_comm (-v) w]

/-- Original `WORD_NEG_SUB` (`wordsScript.sml:3225`): `-(v - w) = w - v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_SUB" 3225
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_sub {width : Nat} [NeZero width] (w v : BitVec width) :
    -(v - w) = w - v := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
    BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.add_comm (-v) w]

/-- Original `WORD_SUB_TRIANGLE` (`wordsScript.sml:3229`):
    `v - w + (w - x) = v - x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_TRIANGLE" 3229
  (words_as_type_indexed_bitvec)]
theorem holWordSub_triangle {width : Nat} [NeZero width] (v w x : BitVec width) :
    v - w + (w - x) = v - x := by
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hstep : -w + (w + -x) = -x := by
    rw [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add]
  rw [hstep]

/-- Original `WORD_NEG_RMUL` (`wordsScript.sml:3265`):
    `-(v * w) = v * -w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_RMUL" 3265
  (words_as_type_indexed_bitvec)]
theorem holWordNegRmul {width : Nat} [NeZero width] (v w : BitVec width) :
    -(v * w) = v * -w := by
  rw [BitVec.mul_comm v w, holWordNegLmul w v, BitVec.mul_comm (-w) v]

/-- Original `WORD_NEG_MUL` (`wordsScript.sml:3269`):
    `-w = -1w * w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_MUL" 3269
  (words_as_type_indexed_bitvec)]
theorem holWordNegMul {width : Nat} [NeZero width] (w : BitVec width) :
    -w = -(1 : BitVec width) * w := by
  simp [BitVec.neg_mul, BitVec.one_mul]

/-- Original `WORD_NEG1_MUL_LCANCEL` (`wordsScript.sml:3276`):
    `-1w * v = -1w * w ⇔ v = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG1_MUL_LCANCEL" 3276
  (words_as_type_indexed_bitvec)]
theorem holWordNegOne_mul_left_cancel {width : Nat} [NeZero width]
    (v w : BitVec width) :
    -(1 : BitVec width) * v = -(1 : BitVec width) * w ↔ v = w := by
  have hv : -(1 : BitVec width) * v = -v := by
    simp [BitVec.neg_mul, BitVec.one_mul]
  have hw : -(1 : BitVec width) * w = -w := by
    simp [BitVec.neg_mul, BitVec.one_mul]
  rw [hv, hw]
  exact holWordEq_neg v w

/-- Original `WORD_NEG1_MUL_RCANCEL` (`wordsScript.sml:3281`):
    `v * -1w = w * -1w ⇔ v = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG1_MUL_RCANCEL" 3281
  (words_as_type_indexed_bitvec)]
theorem holWordNegOne_mul_right_cancel {width : Nat} [NeZero width]
    (v w : BitVec width) :
    v * (-(1 : BitVec width)) = w * (-(1 : BitVec width)) ↔ v = w := by
  have hv : v * (-(1 : BitVec width)) = -v := by
    simp
  have hw : w * (-(1 : BitVec width)) = -w := by
    simp
  rw [hv, hw]
  exact holWordEq_neg v w

/-- Original `WORD_LEFT_SUB_DISTRIB` (`wordsScript.sml:3327`):
    `v * (w - x) = v * w - v * x`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LEFT_SUB_DISTRIB" 3327
  (words_as_type_indexed_bitvec)]
theorem holWordMul_sub {width : Nat} [NeZero width] (v w x : BitVec width) :
    v * (w - x) = v * w - v * x := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.mul_add,
    holWordNegRmul]

/-- Original `WORD_RIGHT_SUB_DISTRIB` (`wordsScript.sml:3333`):
    `(w - x) * v = w * v - x * v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_RIGHT_SUB_DISTRIB" 3333
  (words_as_type_indexed_bitvec)]
theorem holWordSub_mul {width : Nat} [NeZero width] (v w x : BitVec width) :
    (w - x) * v = w * v - x * v := by
  rw [BitVec.mul_comm (w - x) v, BitVec.mul_comm w v,
    BitVec.mul_comm x v]
  exact holWordMul_sub v w x

/-- Original `WORD_LITERAL_MULT` (`wordsScript.sml:3336`): the two negated
    literal-product laws, each at its own independent word dimension. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LITERAL_MULT" 3336
  (words_as_type_indexed_bitvec)]
theorem holWordLiteral_mul :
    (∀ {width : Nat} [NeZero width] (m n : Nat),
      (BitVec.ofNat width m : BitVec width) *
          -(BitVec.ofNat width n : BitVec width) =
        -(BitVec.ofNat width (m * n) : BitVec width)) ∧
    ∀ {width : Nat} [NeZero width] (m n : Nat),
      -(BitVec.ofNat width m : BitVec width) *
          -(BitVec.ofNat width n : BitVec width) =
        (BitVec.ofNat width (m * n) : BitVec width) := by
  constructor
  · intro width _ m n
    rw [← holWordNegRmul (BitVec.ofNat width m) (BitVec.ofNat width n),
      holWordMul_n2w]
  · intro width _ m n
    rw [← holWordNegLmul (BitVec.ofNat width m)
        (-(BitVec.ofNat width n)),
      ← holWordNegRmul (BitVec.ofNat width m) (BitVec.ofNat width n),
      BitVec.neg_neg, holWordMul_n2w]

/-- Original `WORD_LITERAL_ADD` (`wordsScript.sml:3344`): the two negated
    literal-sum laws, each at its own independent word dimension. -/
-- Proof length: HOL 10 lines; Lean 21 proof lines (about 2.1x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LITERAL_ADD" 3344
  (words_as_type_indexed_bitvec)]
theorem holWordLiteral_add :
    (∀ {width : Nat} [NeZero width] (m n : Nat),
      -(BitVec.ofNat width m : BitVec width) +
          -(BitVec.ofNat width n : BitVec width) =
        -(BitVec.ofNat width (m + n) : BitVec width)) ∧
    ∀ {width : Nat} [NeZero width] (m n : Nat),
      (BitVec.ofNat width m : BitVec width) +
          -(BitVec.ofNat width n : BitVec width) =
        if n ≤ m then (BitVec.ofNat width (m - n) : BitVec width)
        else -(BitVec.ofNat width (n - m) : BitVec width) := by
  constructor
  · intro width _ m n
    rw [← holWordNeg_add (BitVec.ofNat width m) (BitVec.ofNat width n),
      holWordAdd_n2w]
  · intro width _ m n
    by_cases hmn : n ≤ m
    · rw [ite_eq_left hmn]
      have hsub : (BitVec.ofNat width (m - n) : BitVec width) =
          (BitVec.ofNat width m : BitVec width) -
            (BitVec.ofNat width n : BitVec width) := by
        rw [BitVec.eq_sub_iff_add_eq, holWordAdd_n2w, Nat.sub_add_cancel hmn]
      rw [hsub, BitVec.sub_eq_add_neg]
    · have hnm : m ≤ n := Nat.le_of_not_ge hmn
      rw [ite_eq_right hmn]
      have hsub : (BitVec.ofNat width (n - m) : BitVec width) =
          (BitVec.ofNat width n : BitVec width) -
            (BitVec.ofNat width m : BitVec width) := by
        rw [BitVec.eq_sub_iff_add_eq, holWordAdd_n2w, Nat.sub_add_cancel hnm]
      rw [hsub, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
        BitVec.neg_neg, BitVec.add_comm (-(BitVec.ofNat width n))
          (BitVec.ofNat width m)]

/-- Original `WORD_SUB_INTRO` (`wordsScript.sml:3361`): seven rewrite
    identities for negated and subtracted products; the fifth conjunct keeps
    HOL's independent word dimension. -/
-- Proof length: HOL 5 lines; Lean 17 proof lines (about 3.4x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB_INTRO" 3361
  (words_as_type_indexed_bitvec)]
theorem holWordSub_intro {width : Nat} [NeZero width] :
    (∀ (x y : BitVec width), -y + x = x - y) ∧
    (∀ (x y : BitVec width), x + -y = x - y) ∧
    (∀ (x y z : BitVec width), -x * y + z = z - x * y) ∧
    (∀ (x y z : BitVec width), z + -x * y = z - x * y) ∧
    (∀ {width2 : Nat} [NeZero width2] (x : BitVec width2),
      -(1 : BitVec width2) * x = -x) ∧
    (∀ (x y z : BitVec width), z - -x * y = z + x * y) ∧
    ∀ (x y z : BitVec width), -x * y - z = -(x * y + z) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y
    rw [BitVec.add_comm (-y) x, BitVec.sub_eq_add_neg]
  · intro x y
    rw [BitVec.sub_eq_add_neg]
  · intro x y z
    rw [BitVec.add_comm (-x * y) z, BitVec.sub_eq_add_neg,
      ← holWordNegLmul x y]
  · intro x y z
    rw [BitVec.sub_eq_add_neg, ← holWordNegLmul x y]
  · intro width2 _ x
    exact (holWordNegMul x).symm
  · intro x y z
    rw [BitVec.sub_eq_add_neg, ← holWordNegLmul x y, BitVec.neg_neg]
  · intro x y z
    rw [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg,
      ← holWordNegLmul x y]

/-- Original `n2w_SUC` (`wordsScript.sml:3378`):
    `n2w (SUC n) = n2w n + 1w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_SUC" 3378
  (words_as_type_indexed_bitvec)]
theorem holN2w_succ {width : Nat} [NeZero width] (n : Nat) :
    (BitVec.ofNat width (Nat.succ n) : BitVec width) =
      (BitVec.ofNat width n : BitVec width) + (1 : BitVec width) := by
  rw [Nat.succ_eq_add_one, ← holWordAdd_n2w]
  rfl

/-- Original `n2w_sub` (`wordsScript.sml:3382`):
    `b ≤ a ⇒ n2w (a - b) = n2w a - n2w b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_sub" 3382
  (words_as_type_indexed_bitvec)]
theorem holN2w_sub {width : Nat} [NeZero width] (a b : Nat)
    (h : b ≤ a) :
    (BitVec.ofNat width (a - b) : BitVec width) =
      (BitVec.ofNat width a : BitVec width) -
        (BitVec.ofNat width b : BitVec width) := by
  rw [BitVec.eq_sub_iff_add_eq, holWordAdd_n2w, Nat.sub_add_cancel h]

/-- Original `n2w_sub_eq_0` (`wordsScript.sml:3390`):
    `a ≤ b ⇒ n2w (a - b) = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_sub_eq_0" 3390
  (words_as_type_indexed_bitvec)]
theorem holN2w_sub_eq_zero {width : Nat} [NeZero width] (a b : Nat)
    (h : a ≤ b) :
    (BitVec.ofNat width (a - b) : BitVec width) = 0 := by
  rw [Nat.sub_eq_zero_of_le h]
  simp

/-- Original `word_bit_0` (`wordsScript.sml:5441`):
    `∀h, ¬word_bit h 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_0" 5441
  (words_as_type_indexed_bitvec)]
theorem holWordBit_zero {width : Nat} [NeZero width] (h : Nat) :
    ¬ (holWordBit h (0 : BitVec width) = true) := by
  simp [holWordBit]

/-- Original `word_bit_thm` (`wordsScript.sml:6012`):
    `word_bit n w ⇔ n < dimindex (:α) ∧ w ' n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_thm" 6012
  (words_as_type_indexed_bitvec)]
theorem holWordBit_iff_lt {width : Nat} [NeZero width] (n : Nat)
    (w : BitVec width) :
    holWordBit n w = (decide (n < width) && w.getLsbD n) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  unfold holWordBit
  have hiff : n ≤ width - 1 ↔ n < width := by omega
  simp [hiff]

/-- Original `word_bit_and` (`wordsScript.sml:6020`): a bit of a bitwise and
    is the Bool conjunction of the operand bits. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_and" 6020
  (words_as_type_indexed_bitvec)]
theorem holWordBit_and {width : Nat} [NeZero width] (n : Nat)
    (w1 w2 : BitVec width) :
    holWordBit n (w1 &&& w2) = (holWordBit n w1 && holWordBit n w2) := by
  simp [holWordBit, BitVec.getLsbD_and, Bool.and_assoc, Bool.and_left_comm]

/-- Original `word_bit_or` (`wordsScript.sml:6029`): a bit of a bitwise or
    is the Bool disjunction of the operand bits. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_or" 6029
  (words_as_type_indexed_bitvec)]
theorem holWordBit_or {width : Nat} [NeZero width] (n : Nat)
    (w1 w2 : BitVec width) :
    holWordBit n (w1 ||| w2) = (holWordBit n w1 || holWordBit n w2) := by
  simp [holWordBit, BitVec.getLsbD_or, Bool.and_or_distrib_left]

/-- Original `WORD_NOT_NOT` (`wordsScript.sml:1340`):
    `~(~a) = a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_NOT" 1340
  (words_as_type_indexed_bitvec)]
theorem holWordNot_not {width : Nat} [NeZero width] (a : BitVec width) :
    ~~~(~~~a) = a := by
  simp

/-- Original `WORD_DE_MORGAN_THM` (`wordsScript.sml:1345`):
    `~(a && b) = ~a || ~b ∧ ~(a || b) = ~a && ~b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_DE_MORGAN_THM" 1345
  (words_as_type_indexed_bitvec)]
theorem holWordDemorgan {width : Nat} [NeZero width] (a b : BitVec width) :
    (~~~(a &&& b) = ~~~a ||| ~~~b) ∧ (~~~(a ||| b) = ~~~a &&& ~~~b) := by
  simp [BitVec.not_and, BitVec.not_or]

/-- Original `WORD_NOT_XOR` (`wordsScript.sml:1350`): the three complement
    laws for xor. -/
-- Proof length: HOL 1 line; Lean 23 proof lines (about 23x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_XOR" 1350
  (words_as_type_indexed_bitvec)]
theorem holWordNot_xor {width : Nat} [NeZero width] (a b : BitVec width) :
    (~~~a ^^^ ~~~b = a ^^^ b) ∧ (a ^^^ ~~~b = ~~~(a ^^^ b)) ∧
      (~~~a ^^^ b = ~~~(a ^^^ b)) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases a.getLsbD i
    all_goals cases b.getLsbD i
    all_goals simp
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases a.getLsbD i
    all_goals cases b.getLsbD i
    all_goals simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, hi, decide_true,
      Bool.true_and]
    cases a.getLsbD i
    all_goals cases b.getLsbD i
    all_goals simp

/-- Original `WORD_AND_CLAUSES` (`wordsScript.sml:1356`): the word all-ones,
    zero and idempotence clauses for bitwise and. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_CLAUSES" 1356
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_clauses {width : Nat} [NeZero width] (a : BitVec width) :
    (BitVec.allOnes width &&& a = a) ∧
    (a &&& BitVec.allOnes width = a) ∧
    ((0 : BitVec width) &&& a = 0) ∧
    (a &&& 0 = 0) ∧
    (a &&& a = a) := by
  simp

/-- Original `WORD_OR_CLAUSES` (`wordsScript.sml:1364`): the word all-ones,
    zero and idempotence clauses for bitwise or. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_OR_CLAUSES" 1364
  (words_as_type_indexed_bitvec)]
theorem holWordOr_clauses {width : Nat} [NeZero width] (a : BitVec width) :
    (BitVec.allOnes width ||| a = BitVec.allOnes width) ∧
    (a ||| BitVec.allOnes width = BitVec.allOnes width) ∧
    ((0 : BitVec width) ||| a = a) ∧
    (a ||| 0 = a) ∧
    (a ||| a = a) := by
  simp

/-- Original `WORD_XOR_CLAUSES` (`wordsScript.sml:1372`): the word all-ones,
    zero and idempotence clauses for xor. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_XOR_CLAUSES" 1372
  (words_as_type_indexed_bitvec)]
theorem holWordXor_clauses {width : Nat} [NeZero width] (a : BitVec width) :
    (BitVec.allOnes width ^^^ a = ~~~a) ∧
    (a ^^^ BitVec.allOnes width = ~~~a) ∧
    ((0 : BitVec width) ^^^ a = a) ∧
    (a ^^^ 0 = a) ∧
    (a ^^^ a = 0) := by
  simp [BitVec.xor_allOnes, BitVec.xor_comm]

/-- Original `WORD_AND_ASSOC` (`wordsScript.sml:1380`): `(a && b) && c = a && b && c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_ASSOC" 1380
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_assoc {width : Nat} [NeZero width] (a b c : BitVec width) :
    (a &&& b) &&& c = a &&& (b &&& c) :=
  BitVec.and_assoc a b c

/-- Original `WORD_OR_ASSOC` (`wordsScript.sml:1385`): `(a || b) || c = a || b || c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_OR_ASSOC" 1385
  (words_as_type_indexed_bitvec)]
theorem holWordOr_assoc {width : Nat} [NeZero width] (a b c : BitVec width) :
    (a ||| b) ||| c = a ||| (b ||| c) :=
  BitVec.or_assoc a b c

/-- Original `WORD_XOR_ASSOC` (`wordsScript.sml:1390`): `(a ?? b) ?? c = a ?? b ?? c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_XOR_ASSOC" 1390
  (words_as_type_indexed_bitvec)]
theorem holWordXor_assoc {width : Nat} [NeZero width] (a b c : BitVec width) :
    (a ^^^ b) ^^^ c = a ^^^ (b ^^^ c) :=
  BitVec.xor_assoc a b c

/-- Original `WORD_AND_COMM` (`wordsScript.sml:1395`): `a && b = b && a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_COMM" 1395
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_comm {width : Nat} [NeZero width] (a b : BitVec width) :
    a &&& b = b &&& a :=
  BitVec.and_comm a b

/-- Original `WORD_OR_COMM` (`wordsScript.sml:1400`): `a || b = b || a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_OR_COMM" 1400
  (words_as_type_indexed_bitvec)]
theorem holWordOr_comm {width : Nat} [NeZero width] (a b : BitVec width) :
    a ||| b = b ||| a :=
  BitVec.or_comm a b

/-- Original `WORD_XOR_COMM` (`wordsScript.sml:1405`): `a ?? b = b ?? a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_XOR_COMM" 1405
  (words_as_type_indexed_bitvec)]
theorem holWordXor_comm {width : Nat} [NeZero width] (a b : BitVec width) :
    a ^^^ b = b ^^^ a :=
  BitVec.xor_comm a b

/-- Original `WORD_AND_IDEM` (`wordsScript.sml:1410`): `a && a = a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_IDEM" 1410
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_idem {width : Nat} [NeZero width] (a : BitVec width) :
    a &&& a = a := by
  simp

/-- Original `WORD_OR_IDEM` (`wordsScript.sml:1415`): `a || a = a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_OR_IDEM" 1415
  (words_as_type_indexed_bitvec)]
theorem holWordOr_idem {width : Nat} [NeZero width] (a : BitVec width) :
    a ||| a = a := by
  simp

/-- Original `WORD_AND_ABSORD` (`wordsScript.sml:1420`): `a || a && b = a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_ABSORD" 1420
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_absord {width : Nat} [NeZero width] (a b : BitVec width) :
    a ||| (a &&& b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals simp

/-- Original `WORD_OR_ABSORB` (`wordsScript.sml:1425`): `a && (a || b) = a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_OR_ABSORB" 1425
  (words_as_type_indexed_bitvec)]
theorem holWordOr_absorb {width : Nat} [NeZero width] (a b : BitVec width) :
    a &&& (a ||| b) = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals simp

/-- Original `WORD_AND_COMP` (`wordsScript.sml:1430`): `a && ~a = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_COMP" 1430
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_comp {width : Nat} [NeZero width] (a : BitVec width) :
    a &&& ~~~a = 0 :=
  BitVec.and_not_self a

/-- Original `WORD_OR_COMP` (`wordsScript.sml:1435`): `a || ~a = Tw`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_OR_COMP" 1435
  (words_as_type_indexed_bitvec)]
theorem holWordOr_comp {width : Nat} [NeZero width] (a : BitVec width) :
    a ||| ~~~a = BitVec.allOnes width :=
  BitVec.or_not_self a

/-- Original `WORD_XOR_COMP` (`wordsScript.sml:1440`): `a ?? ~a = Tw`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_XOR_COMP" 1440
  (words_as_type_indexed_bitvec)]
theorem holWordXor_comp {width : Nat} [NeZero width] (a : BitVec width) :
    a ^^^ ~~~a = BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
    hi, decide_true, Bool.true_and]
  cases a.getLsbD i
  all_goals simp

/-- Original `WORD_RIGHT_AND_OVER_OR` (`wordsScript.sml:1445`):
    `(a || b) && c = a && c || b && c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_RIGHT_AND_OVER_OR" 1445
  (words_as_type_indexed_bitvec)]
theorem holWordRightAndOverOr {width : Nat} [NeZero width] (a b c : BitVec width) :
    (a ||| b) &&& c = (a &&& c) ||| (b &&& c) :=
  BitVec.and_or_distrib_right

/-- Original `WORD_RIGHT_OR_OVER_AND` (`wordsScript.sml:1450`):
    `a && b || c = (a || c) && (b || c)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_RIGHT_OR_OVER_AND" 1450
  (words_as_type_indexed_bitvec)]
theorem holWordRightOrOverAnd {width : Nat} [NeZero width] (a b c : BitVec width) :
    (a &&& b) ||| c = (a ||| c) &&& (b ||| c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals cases c.getLsbD i
  all_goals simp

/-- Original `WORD_RIGHT_AND_OVER_XOR` (`wordsScript.sml:1455`):
    `(a ?? b) && c = a && c ?? b && c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_RIGHT_AND_OVER_XOR" 1455
  (words_as_type_indexed_bitvec)]
theorem holWordRightAndOverXor {width : Nat} [NeZero width] (a b c : BitVec width) :
    (a ^^^ b) &&& c = (a &&& c) ^^^ (b &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals cases c.getLsbD i
  all_goals simp

/-- Original `WORD_LEFT_AND_OVER_OR` (`wordsScript.sml:1460`):
    `a && (b || c) = a && b || a && c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LEFT_AND_OVER_OR" 1460
  (words_as_type_indexed_bitvec)]
theorem holWordLeftAndOverOr {width : Nat} [NeZero width] (a b c : BitVec width) :
    a &&& (b ||| c) = (a &&& b) ||| (a &&& c) :=
  BitVec.and_or_distrib_left

/-- Original `WORD_LEFT_OR_OVER_AND` (`wordsScript.sml:1465`):
    `a || b && c = (a || b) && (a || c)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LEFT_OR_OVER_AND" 1465
  (words_as_type_indexed_bitvec)]
theorem holWordLeftOrOverAnd {width : Nat} [NeZero width] (a b c : BitVec width) :
    a ||| (b &&& c) = (a ||| b) &&& (a ||| c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals cases c.getLsbD i
  all_goals simp

/-- Original `WORD_LEFT_AND_OVER_XOR` (`wordsScript.sml:1470`):
    `a && (b ?? c) = a && b ?? a && c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LEFT_AND_OVER_XOR" 1470
  (words_as_type_indexed_bitvec)]
theorem holWordLeftAndOverXor {width : Nat} [NeZero width] (a b c : BitVec width) :
    a &&& (b ^^^ c) = (a &&& b) ^^^ (a &&& c) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals cases c.getLsbD i
  all_goals simp

/-- Original `WORD_XOR` (`wordsScript.sml:1475`):
    `a ?? b = a && ~b || b && ~a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_XOR" 1475
  (words_as_type_indexed_bitvec)]
theorem holWordXor {width : Nat} [NeZero width] (a b : BitVec width) :
    a ^^^ b = (a &&& ~~~b) ||| (b &&& ~~~a) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_or,
    BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals simp

/-- Original `word_T` (`wordsScript.sml:1253`): every in-range bit of the
    all-ones word is true. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_T" 1253
  (words_as_type_indexed_bitvec)]
theorem holWordT_bits {width : Nat} [NeZero width] (i : Nat)
    (hi : i < width) :
    (BitVec.allOnes width : BitVec width).getLsbD i = true := by
  simp [hi]

/-- Original `WORD_NEG_1` (`wordsScript.sml:1298`):
    `-1w = word_T`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_1" 1298
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_one {width : Nat} [NeZero width] :
    -(1 : BitVec width) = BitVec.allOnes width :=
  BitVec.neg_one_eq_allOnes

/-- Original `word_lsb_word_T` (`wordsScript.sml:5445`):
    `word_lsb (-1w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lsb_word_T" 5445
  (words_as_type_indexed_bitvec)]
theorem holWordLsb_wordT {width : Nat} [NeZero width] :
    holWordLsb (-(1 : BitVec width)) = true := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  unfold holWordLsb
  rw [holWordNeg_one]
  simp [hpos]

/-- Original `word_msb_word_T` (`wordsScript.sml:5452`):
    `word_msb (-1w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_msb_word_T" 5452
  (words_as_type_indexed_bitvec)]
theorem holWordMsb_wordT {width : Nat} [NeZero width] :
    holWordMsb (-(1 : BitVec width)) = true := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  unfold holWordMsb
  have hlt : width - 1 < width := by omega
  rw [holWordNeg_one]
  simp [hlt]

/-- Original `word_bit_0_word_T` (`wordsScript.sml:5459`):
    `word_bit 0 (-1w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_0_word_T" 5459
  (words_as_type_indexed_bitvec)]
theorem holWordBit_zero_wordT {width : Nat} [NeZero width] :
    holWordBit 0 (-(1 : BitVec width)) = true := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  unfold holWordBit
  have hb : 0 ≤ width - 1 := by omega
  rw [holWordNeg_one]
  simp [hb, hpos]

/-- Original `word_T_not_zero` (`wordsScript.sml:5614`):
    `-1w ≠ 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_T_not_zero" 5614
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_one_ne_zero {width : Nat} [NeZero width] :
    -(1 : BitVec width) ≠ (0 : BitVec width) := by
  intro h
  rw [holWordNeg_one] at h
  have hbit := congrArg (fun w : BitVec width => w.getLsbD 0) h
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  simp [hpos] at hbit

/-- Original `word_bit_lsl` (`wordsScript.sml:6038`):
    `word_bit n (w << i) ⇔ word_bit (n - i) w ∧ n < dimindex ∧ i ≤ n`. -/
-- Proof length: HOL 2 lines; Lean 13 proof lines (about 6.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_lsl" 6038
  (words_as_type_indexed_bitvec)]
theorem holWordBit_lsl {width : Nat} [NeZero width] (n : Nat)
    (w : BitVec width) (i : Nat) :
    holWordBit n (w <<< i) =
      (holWordBit (n - i) w && (decide (n < width) && decide (i ≤ n))) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  by_cases hn : n < width
  · have hleW : n ≤ width - 1 := by omega
    by_cases hle : i ≤ n
    · have hsubW : n - i ≤ width - 1 := by omega
      have hsubLt : n - i < width := by omega
      have hnot : ¬ n < i := by omega
      simp [holWordBit, hn, hleW, hle, hsubW, hnot]
      rw [BitVec.getLsbD_eq_getElem hsubLt]
    · have hni : n < i := by omega
      simp [holWordBit, hn, hleW, hle, hni]
  · have hnW : ¬ n ≤ width - 1 := by omega
    simp [holWordBit, hn, hnW]

/-- Flapjack-only helper decomposing the bit of `w && n2w (2 ^ n)` used by
    `word_bit_test`; it has no standalone HOL declaration. -/
private theorem getLsbD_and_n2w_pow {width : Nat} [NeZero width]
    (n : Nat) (w : BitVec width) (i : Nat) (hi : i < width) :
    (w &&& BitVec.ofNat width (2 ^ n)).getLsbD i =
      (w.getLsbD i && decide (n = i)) := by
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_two_pow, hi]

/-- Original `word_bit_test` (`wordsScript.sml:6046`):
    `word_bit n w ⇔ w && n2w (2 ** n) ≠ 0w`. -/
-- Proof length: HOL 6 lines; Lean 49 proof lines + 2 helper lines (about 8.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bit_test" 6046
  (words_as_type_indexed_bitvec)]
theorem holWordBit_test {width : Nat} [NeZero width] (n : Nat)
    (w : BitVec width) :
    holWordBit n w = decide ((w &&& BitVec.ofNat width (2 ^ n)) ≠ 0) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  by_cases hn : n < width
  · have hiff : (w &&& BitVec.ofNat width (2 ^ n)) = 0 ↔
        w.getLsbD n = false := by
      constructor
      · intro hzero
        have hnl := getLsbD_and_n2w_pow n w n hn
        rw [hzero] at hnl
        simp [BitVec.getLsbD_zero] at hnl
        exact hnl
      · intro hwfalse
        apply (holWord_eq_zero _).mpr
        intro i hi
        rw [getLsbD_and_n2w_pow n w i hi]
        by_cases hni : n = i
        · subst hni
          simp [hwfalse]
        · have hdec : decide (n = i) = false :=
            decide_eq_false_iff_not.mpr hni
          simp [hdec]
    have hwbit : holWordBit n w = w.getLsbD n := by
      rw [holWordBit_iff_lt]
      simp [hn]
    cases hb : w.getLsbD n
    · have hzero : w &&& BitVec.ofNat width (2 ^ n) = 0 := hiff.mpr hb
      have hnz : ¬ ((w &&& BitVec.ofNat width (2 ^ n)) ≠ 0) := by
        simp [hzero]
      rw [hwbit, hb, decide_eq_false_iff_not.mpr hnz]
    · have hnz : (w &&& BitVec.ofNat width (2 ^ n)) ≠ 0 := by
        intro h0
        have hfalse := hiff.mp h0
        rw [hb] at hfalse
        cases hfalse
      rw [hwbit, hb, decide_eq_true_eq.mpr hnz]
  · have hw : holWordBit n w = false := by
      rw [holWordBit_iff_lt]
      simp [hn]
    have hzero : w &&& BitVec.ofNat width (2 ^ n) = 0 := by
      apply (holWord_eq_zero _).mpr
      intro i hi
      rw [getLsbD_and_n2w_pow n w i hi]
      have hni : n ≠ i := by omega
      have hdec : decide (n = i) = false :=
        decide_eq_false_iff_not.mpr hni
      simp [hdec]
    rw [hw]
    have hnz : ¬ ((w &&& BitVec.ofNat width (2 ^ n)) ≠ 0) := by
      simp [hzero]
    exact (decide_eq_false_iff_not.mpr hnz).symm

/-- Original `WORD_ADD_OR` (`wordsScript.sml:1512`):
    `a && b = 0w ⇒ a + b = a || b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_OR" 1512
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_or {width : Nat} [NeZero width] (a b : BitVec width)
    (h : a &&& b = 0) :
    a + b = a ||| b :=
  BitVec.add_eq_or_of_and_eq_zero a b h

/-- Original `WORD_ADD_XOR` (`wordsScript.sml:1530`):
    `a && b = 0w ⇒ a + b = a ?? b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_XOR" 1530
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_xor {width : Nat} [NeZero width] (a b : BitVec width)
    (h : a &&& b = 0) : a + b = a ^^^ b := by
  rw [holWordAdd_or a b h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_xor]
  have hiand := congrArg (fun x : BitVec width => x.getLsbD i) h
  simp [BitVec.getLsbD_and] at hiand
  cases ha : a.getLsbD i
  all_goals cases hb : b.getLsbD i
  all_goals simp [ha, hb] at hiand ⊢

/-- Original `WORD_AND_EXP_SUB1` (`wordsScript.sml:1539`):
    `n2w n && n2w (2 ** m - 1) = n2w (n MOD 2 ** m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_AND_EXP_SUB1" 1539
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_expSub1 {width : Nat} [NeZero width] (m n : Nat) :
    ((BitVec.ofNat width n : BitVec width) &&&
      (BitVec.ofNat width (2 ^ m - 1) : BitVec width)) =
    (BitVec.ofNat width (n % 2 ^ m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat]
  simp only [hi, decide_true, Bool.true_and]
  rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  exact Bool.and_comm (n.testBit i) (decide (i < m))

/-- Original `WORD_NEG` (`wordsScript.sml:3077`):
    `-w = ~w + 1w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG" 3077
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_eq_not_add {width : Nat} [NeZero width]
    (w : BitVec width) :
    -w = ~~~w + (1 : BitVec width) :=
  BitVec.neg_eq_not_add w

/-- Original `WORD_NOT` (`wordsScript.sml:3085`):
    `~w = -w - 1w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT" 3085
  (words_as_type_indexed_bitvec)]
theorem holWordNot_eq_neg_sub {width : Nat} [NeZero width]
    (w : BitVec width) :
    ~~~w = -w - (1 : BitVec width) := by
  rw [BitVec.neg_eq_not_add]
  exact (BitVec.add_sub_cancel (~~~w) (1 : BitVec width)).symm

/-- Original `WORD_NOT_0` (`wordsScript.sml:3236`):
    `~0w = -1w` (the all-ones word). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_0" 3236
  (words_as_type_indexed_bitvec)]
theorem holWordNot_zero {width : Nat} [NeZero width] :
    ~~~(0 : BitVec width) = BitVec.allOnes width :=
  BitVec.not_zero

/-- Original `WORD_NOT_T` (`wordsScript.sml:3240`):
    `~word_T = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_T" 3240
  (words_as_type_indexed_bitvec)]
theorem holWordNot_wordT {width : Nat} [NeZero width] :
    ~~~(BitVec.allOnes width : BitVec width) = 0 :=
  BitVec.not_allOnes

/-- Original `WORD_NEG_T` (`wordsScript.sml:3245`):
    `-word_T = 1w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_T" 3245
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_wordT {width : Nat} [NeZero width] :
    -(BitVec.allOnes width : BitVec width) = (1 : BitVec width) := by
  rw [← holWordNeg_one]
  simp

/-- Original `WORD_MULT_SUC` (`wordsScript.sml:3250`):
    `v * n2w (n + 1) = v * n2w n + v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MULT_SUC" 3250
  (words_as_type_indexed_bitvec)]
theorem holWordMul_succ {width : Nat} [NeZero width] (v : BitVec width)
    (n : Nat) :
    v * (BitVec.ofNat width (n + 1) : BitVec width) =
      v * (BitVec.ofNat width n : BitVec width) + v := by
  have h : (BitVec.ofNat width (n + 1) : BitVec width) =
      (BitVec.ofNat width n : BitVec width) + (1 : BitVec width) := by
    rw [BitVec.ofNat_add]
    simp
  rw [h, BitVec.mul_add]
  simp

/-- Original `WORD_ADD_BIT0` (`wordsScript.sml:3298`):
    `(a + b) ' 0 ⇔ (a ' 0 ⇎ b ' 0)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_BIT0" 3298
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_bit0 {width : Nat} [NeZero width] (a b : BitVec width) :
    (a + b).getLsbD 0 = (a.getLsbD 0 ^^ b.getLsbD 0) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  rw [BitVec.getLsbD_add hpos]
  simp [BitVec.carry_zero]

/-- Original `word_and_lsl_eq_0` (`wordsScript.sml:6096`):
    `w2n w1 < 2 ** n ⇒ w1 && w2 << n = 0w`. -/
-- Proof length: HOL 4 lines; Lean 14 proof lines (about 3.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "word_and_lsl_eq_0" 6096
  (words_as_type_indexed_bitvec)]
theorem holWordAnd_lsl_zero {width : Nat} [NeZero width] (w1 : BitVec width)
    (n : Nat) (w2 : BitVec width) (h : w1.toNat < 2 ^ n) :
    w1 &&& (w2 <<< n) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hin : i < n
  · simp [hin]
  · have hge : n ≤ i := by omega
    have hpi : w1.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hge)
    have hbit : w1.toNat.testBit i = false := Nat.testBit_lt_two_pow hpi
    have hwbit : w1.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
      exact hbit
    simp [hin, hwbit]

/-- Original `word_1comp_n2w` (`wordsScript.sml:1054`):
    `~(n2w n) = n2w (dimword - 1 - n MOD dimword)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_1comp_n2w" 1054
  (words_as_type_indexed_bitvec)]
theorem holWord1Comp_n2w {width : Nat} [NeZero width] (n : Nat) :
    ~~~(BitVec.ofNat width n : BitVec width) =
      (BitVec.ofNat width (2 ^ width - 1 - n % 2 ^ width) :
        BitVec width) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hlt : n % 2 ^ width < 2 ^ width :=
    Nat.mod_lt _ (Nat.two_pow_pos width)
  have hpos : 0 < 2 ^ width := Nat.two_pow_pos width
  have hx : 2 ^ width - 1 - n % 2 ^ width < 2 ^ width := by omega
  rw [Nat.mod_eq_of_lt hx]

/-- Original `word_2comp_n2w` (`wordsScript.sml:1060`):
    `-(n2w n) = n2w (dimword - n MOD dimword)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_2comp_n2w" 1060
  (words_as_type_indexed_bitvec)]
theorem holWord2Comp_n2w {width : Nat} [NeZero width] (n : Nat) :
    -(BitVec.ofNat width n : BitVec width) =
      (BitVec.ofNat width (2 ^ width - n % 2 ^ width) : BitVec width) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `WORD_MUL_LSL` (`wordsScript.sml:3800`):
    `a << n = n2w (2 ** n) * a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MUL_LSL" 3800
  (words_as_type_indexed_bitvec)]
theorem holWordMul_lsl {width : Nat} [NeZero width] (a : BitVec width)
    (n : Nat) :
    a <<< n = (BitVec.ofNat width (2 ^ n) : BitVec width) * a := by
  have htwo : BitVec.twoPow width n =
      (BitVec.ofNat width (2 ^ n) : BitVec width) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  rw [BitVec.shiftLeft_eq_mul_twoPow, htwo, BitVec.mul_comm]

/-- Original `WORD_ADD_LSL` (`wordsScript.sml:3810`):
    `(a + b) << n = a << n + b << n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_LSL" 3810
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_lsl {width : Nat} [NeZero width] (n : Nat)
    (a b : BitVec width) :
    (a + b) <<< n = a <<< n + b <<< n := by
  rw [holWordMul_lsl (a + b) n, holWordMul_lsl a n, holWordMul_lsl b n,
    BitVec.mul_add]

/-- Original `LSR_BITWISE` (`wordsScript.sml:3855`): logical shift right
    distributes over and, or and xor. -/
-- Proof length: HOL 2 lines; Lean 20 proof lines (about 10x).
@[hol "HOL/src/n-bit/wordsScript.sml" "LSR_BITWISE" 3855
  (words_as_type_indexed_bitvec)]
theorem holWordLsr_bitwise {width : Nat} [NeZero width] :
    (∀ (n : Nat) (v w : BitVec width),
      (w >>> n) &&& (v >>> n) = (w &&& v) >>> n) ∧
    (∀ (n : Nat) (v w : BitVec width),
      (w >>> n) ||| (v >>> n) = (w ||| v) >>> n) ∧
    (∀ (n : Nat) (v w : BitVec width),
      (w >>> n) ^^^ (v >>> n) = (w ^^^ v) >>> n) := by
  constructor
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_and]
  constructor
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_or]
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_xor]

/-- Original `LSL_BITWISE` (`wordsScript.sml:3864`): logical shift left
    distributes over and, or and xor. -/
-- Proof length: HOL 2 lines; Lean 20 proof lines (about 10x).
@[hol "HOL/src/n-bit/wordsScript.sml" "LSL_BITWISE" 3864
  (words_as_type_indexed_bitvec)]
theorem holWordLsl_bitwise {width : Nat} [NeZero width] :
    (∀ (n : Nat) (v w : BitVec width),
      (w <<< n) &&& (v <<< n) = (w &&& v) <<< n) ∧
    (∀ (n : Nat) (v w : BitVec width),
      (w <<< n) ||| (v <<< n) = (w ||| v) <<< n) ∧
    (∀ (n : Nat) (v w : BitVec width),
      (w <<< n) ^^^ (v <<< n) = (w ^^^ v) <<< n) := by
  constructor
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hin : i < n
    · simp [hi, hin]
    · simp [hi, hin]
  constructor
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hin : i < n
    · simp [hi, hin]
    · simp [hi, hin]
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    by_cases hin : i < n
    · simp [hi, hin]
    · simp [hi, hin]

/-- Original `WORD_2COMP_LSL` (`wordsScript.sml:3889`):
    `(-a) << n = -(a << n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_2COMP_LSL" 3889
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_lsl {width : Nat} [NeZero width] (n : Nat)
    (a : BitVec width) :
    (-a) <<< n = -(a <<< n) := by
  rw [holWordMul_lsl (-a) n, holWordMul_lsl a n, BitVec.mul_neg]

/-- Original `ASR_ADD` (`wordsScript.sml:3430`):
    `w >> m >> n = w >> (m + n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ASR_ADD" 3430
  (words_as_type_indexed_bitvec)]
theorem holWordAsr_add {width : Nat} [NeZero width] (w : BitVec width)
    (m n : Nat) :
    (w.sshiftRight m).sshiftRight n = w.sshiftRight (m + n) :=
  (BitVec.sshiftRight_add).symm

/-- Original `LSR_ADD` (`wordsScript.sml:3437`):
    `w >>> m >>> n = w >>> (m + n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "LSR_ADD" 3437
  (words_as_type_indexed_bitvec)]
theorem holWordLsr_add {width : Nat} [NeZero width] (w : BitVec width)
    (m n : Nat) :
    (w >>> m) >>> n = w >>> (m + n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_add]

/-- Original `LSL_ADD` (`wordsScript.sml:3450`):
    `w << m << n = w << (m + n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "LSL_ADD" 3450
  (words_as_type_indexed_bitvec)]
theorem holWordLsl_add {width : Nat} [NeZero width] (w : BitVec width)
    (m n : Nat) :
    (w <<< m) <<< n = w <<< (m + n) :=
  (BitVec.shiftLeft_add w m n).symm

/-- Original `ASR_UINT_MAX` (`wordsScript.sml:3463`):
    `word_T >> n = word_T`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ASR_UINT_MAX" 3463
  (words_as_type_indexed_bitvec)]
theorem holWordAsr_wordT {width : Nat} [NeZero width] (n : Nat) :
    (BitVec.allOnes width : BitVec width).sshiftRight n =
      BitVec.allOnes width := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sshiftRight, BitVec.toNat_allOnes]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hmsb : (BitVec.allOnes width : BitVec width).msb = true :=
    BitVec.msb_allOnes hpos
  simp [hmsb]

/-- Original `LSR_LIMIT` (`wordsScript.sml:3468`):
    `dimindex ≤ n ⇒ w >>> n = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "LSR_LIMIT" 3468
  (words_as_type_indexed_bitvec)]
theorem holWordLsr_limit {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) (h : width ≤ n) :
    w >>> n = 0 :=
  BitVec.ushiftRight_eq_zero h

/-- Original `LSL_LIMIT` (`wordsScript.sml:3474`):
    `dimindex ≤ n ⇒ w << n = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "LSL_LIMIT" 3474
  (words_as_type_indexed_bitvec)]
theorem holWordLsl_limit {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) (h : width ≤ n) :
    w <<< n = 0 :=
  BitVec.shiftLeft_eq_zero h

/-- Original `LSL_ONE` (`wordsScript.sml:3503`):
    `w << 1 = w + w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "LSL_ONE" 3503
  (words_as_type_indexed_bitvec)]
theorem holWordLsl_one {width : Nat} [NeZero width] (w : BitVec width) :
    w <<< 1 = w + w := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  have htwo : BitVec.twoPow width 1 = (2 : BitVec width) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_twoPow, BitVec.toNat_ofNat]
  rw [htwo]
  simpa using (BitVec.mul_two (x := w))

/-- Original `ROR_UINT_MAX` (`wordsScript.sml:3514`):
    `word_T #>> n = word_T`. -/
-- Proof length: HOL 1 line; Lean 10 proof lines (about 10x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ROR_UINT_MAX" 3514
  (words_as_type_indexed_bitvec)]
theorem holWordRor_wordT {width : Nat} [NeZero width] (n : Nat) :
    (BitVec.allOnes width : BitVec width).rotateRight n =
      BitVec.allOnes width := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRight, BitVec.getLsbD_allOnes]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hlt : n % width < width := Nat.mod_lt _ hpos
  by_cases hc : i < width - n % width
  · have h1 : n % width + i < width := by omega
    simp [hc, h1, hi]
  · have h2 : i - (width - n % width) < width := by omega
    simp [hc, h2, hi]

/-- Flapjack-only helper decomposing `rotateRightAux` at zero for
    `holWordRor_cycle`; it has no standalone HOL declaration. -/
private theorem rotateRightAux_zero {width : Nat} (x : BitVec width) :
    x.rotateRightAux 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_rotateRightAux_of_lt (r := 0) (x := x) (i := i) hi]
  simp

/-- Original `ROR_CYCLE` (`wordsScript.sml:3482`):
    `w #>> (n * dimindex) = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ROR_CYCLE" 3482
  (words_as_type_indexed_bitvec)]
theorem holWordRor_cycle {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) :
    w.rotateRight (n * width) = w := by
  simp [BitVec.rotateRight, rotateRightAux_zero]

/-- Original `ROR_MOD` (`wordsScript.sml:3488`):
    `w #>> (n MOD dimindex) = w #>> n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ROR_MOD" 3488
  (words_as_type_indexed_bitvec)]
theorem holWordRor_mod {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) :
    w.rotateRight (n % width) = w.rotateRight n := by
  simp [BitVec.rotateRight]

/-- Original `ROL_MOD` (`wordsScript.sml:3494`):
    `w #<< (n MOD dimindex) = w #<< n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ROL_MOD" 3494
  (words_as_type_indexed_bitvec)]
theorem holWordRol_mod {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) :
    w.rotateLeft (n % width) = w.rotateLeft n := by
  simp [BitVec.rotateLeft]

/-- Flapjack-only helper relating the tagged `holWordMsb` to `BitVec.msb`,
    used by `ASR_LIMIT`; it has no standalone HOL declaration. -/
private theorem holWordMsb_eq_bitvecMsb {width : Nat} [NeZero width]
    (w : BitVec width) : holWordMsb w = w.msb := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  rw [BitVec.msb_eq_getMsbD_zero, BitVec.getMsbD_eq_getLsbD]
  unfold holWordMsb
  simp [hpos]

/-- Original `ASR_LIMIT` (`wordsScript.sml:3456`):
    `dimindex ≤ n ⇒ w >> n = if word_msb w then word_T else 0w`. -/
-- Proof length: HOL 1 line; Lean 10 proof lines + 4 helper lines (about 14x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ASR_LIMIT" 3456
  (words_as_type_indexed_bitvec)]
theorem holWordAsr_limit {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) (h : width ≤ n) :
    w.sshiftRight n =
      if holWordMsb w then BitVec.allOnes width else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_sshiftRight]
  have hni : ¬ width ≤ i := by omega
  have hcond : ¬ n + i < width := by omega
  have hmsb := holWordMsb_eq_bitvecMsb w
  simp [hni, hcond, hmsb]
  cases hb : w.msb
  · simp
  · simp [hi]

/-- Original `ZERO_SHIFT` (`wordsScript.sml:3604`): shifting the zero word
    left, arithmetically right, logically right, or in either rotational
    direction yields zero, all over one shared word dimension. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ZERO_SHIFT" 3604
  (words_as_type_indexed_bitvec)]
theorem holWordZero_shift {width : Nat} [NeZero width] :
    (∀ n : Nat, (0 : BitVec width) <<< n = 0) ∧
    (∀ n : Nat, (0 : BitVec width).sshiftRight n = 0) ∧
    (∀ n : Nat, (0 : BitVec width) >>> n = 0) ∧
    (∀ n : Nat, (0 : BitVec width).rotateLeft n = 0) ∧
    (∀ n : Nat, (0 : BitVec width).rotateRight n = 0) := by
  simp [BitVec.rotateLeft_def, BitVec.rotateRight_def]

/-- Original `SHIFT_ZERO` (`wordsScript.sml:3622`): shifting or rotating by
    zero does not change the word. -/
-- Proof length: HOL 1 line; Lean 13 proof lines (about 13x).
@[hol "HOL/src/n-bit/wordsScript.sml" "SHIFT_ZERO" 3622
  (words_as_type_indexed_bitvec)]
theorem holWordShift_zero :
    (∀ {width : Nat} [NeZero width] (a : BitVec width), a <<< 0 = a) ∧
    (∀ {width : Nat} [NeZero width] (a : BitVec width), a.sshiftRight 0 = a) ∧
    (∀ {width : Nat} [NeZero width] (a : BitVec width), a >>> 0 = a) ∧
    (∀ {width : Nat} [NeZero width] (a : BitVec width), a.rotateLeft 0 = a) ∧
    (∀ {width : Nat} [NeZero width] (a : BitVec width), a.rotateRight 0 = a) := by
  have hrotR : ∀ {width : Nat} [NeZero width] (a : BitVec width),
      a.rotateRight 0 = a := by
    intro width _ a
    rw [BitVec.rotateRight_def]
    simp [Nat.zero_mod, Nat.sub_zero,
      BitVec.shiftLeft_eq_zero (Nat.le_refl width)]
  have hrotL : ∀ {width : Nat} [NeZero width] (a : BitVec width),
      a.rotateLeft 0 = a := by
    intro width _ a
    rw [BitVec.rotateLeft_def]
    simp [Nat.zero_mod, Nat.sub_zero,
      BitVec.ushiftRight_eq_zero (Nat.le_refl width)]
  exact ⟨by simp, by simp, by simp, hrotL, hrotR⟩

/-- Original `FCP_T_F` (`wordsScript.sml:1260`):
    `(FCP (K T) = word_T) ∧ (FCP (K F) = 0w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "FCP_T_F" 1260
  (words_as_type_indexed_bitvec)]
theorem holFcp_T_F {widthA : Nat} [NeZero widthA]
    {widthB : Nat} [NeZero widthB] :
    ((holFcpWord (fun _ : Nat => true) : BitVec widthA) =
        BitVec.allOnes widthA) ∧
      ((holFcpWord (fun _ : Nat => false) : BitVec widthB) =
        (0 : BitVec widthB)) := by
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_holFcpWord]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_holFcpWord]
    simp

/-- Original `WORD_NEG_1_T` (`wordsScript.sml:1308`):
    `∀i < dimindex, (-1w) ' i`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NEG_1_T" 1308
  (words_as_type_indexed_bitvec)]
theorem holWordNegOne_bits {width : Nat} [NeZero width] (i : Nat)
    (hi : i < width) :
    (-(1 : BitVec width) : BitVec width).getLsbD i = true := by
  rw [holWordNeg_one]
  exact holWordT_bits i hi

/-- Original `WORD_MSB_1COMP` (`wordsScript.sml:1311`):
    `word_msb ~w = ~word_msb w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MSB_1COMP" 1311
  (words_as_type_indexed_bitvec)]
theorem holWordMsb_not {width : Nat} [NeZero width] (w : BitVec width) :
    holWordMsb (~~~w) = !(holWordMsb w) := by
  unfold holWordMsb
  rw [BitVec.getLsbD_not]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hlt : width - 1 < width := by omega
  simp [hlt]

/-- Original `w2n_minus1` (`wordsScript.sml:1317`):
    `w2n (-1w) = dimword - 1`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_minus1" 1317
  (words_as_type_indexed_bitvec)]
theorem holW2n_negOne {width : Nat} [NeZero width] :
    (-(1 : BitVec width) : BitVec width).toNat = 2 ^ width - 1 := by
  rw [holWordNeg_one]
  exact BitVec.toNat_allOnes

/-- Original `w2n_plus1` (`wordsScript.sml:1323`):
    `w2n a + 1 = if a = word_T then dimword else w2n (a + 1w)`. -/
-- Proof length: HOL 5 lines; Lean 17 proof lines (about 3.4x).
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_plus1" 1323
  (words_as_type_indexed_bitvec)]
theorem holW2n_plus1 {width : Nat} [NeZero width] (a : BitVec width) :
    a.toNat + 1 =
      if a = (BitVec.allOnes width : BitVec width) then 2 ^ width
      else (a + (1 : BitVec width)).toNat := by
  by_cases h : a = (BitVec.allOnes width : BitVec width)
  · subst h
    rw [ite_eq_left rfl, BitVec.toNat_allOnes]
    have h1 : 1 ≤ 2 ^ width := Nat.one_le_two_pow
    omega
  · rw [ite_eq_right h]
    have hne : a.toNat ≠ 2 ^ width - 1 := by
      intro ht
      apply h
      apply BitVec.eq_of_toNat_eq
      rw [ht, BitVec.toNat_allOnes]
    have hbound : a.toNat + 1 < 2 ^ width := by
      have ha := a.isLt
      omega
    have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
    rw [BitVec.toNat_add]
    simp [BitVec.toNat_one hpos, Nat.mod_eq_of_lt hbound]

/-- Original `w2n_n2w` (`wordsScript.sml:870`):
    `w2n (n2w n) = n MOD dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_n2w" 870
  (words_as_type_indexed_bitvec)]
theorem holW2n_n2w {width : Nat} [NeZero width] (n : Nat) :
    (BitVec.ofNat width n : BitVec width).toNat = n % 2 ^ width :=
  BitVec.toNat_ofNat n width

/-- Original `n2w_w2n` (`wordsScript.sml:900`):
    `n2w (w2n w) = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_w2n" 900
  (words_as_type_indexed_bitvec)]
theorem holN2w_w2n {width : Nat} [NeZero width] (w : BitVec width) :
    (BitVec.ofNat width w.toNat : BitVec width) = w := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Original `word_nchotomy` (`wordsScript.sml:906`):
    `∀w, ∃n, w = n2w n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_nchotomy" 906
  (words_as_type_indexed_bitvec)]
theorem holWord_nchotomy {width : Nat} [NeZero width] (w : BitVec width) :
    ∃ n, w = (BitVec.ofNat width n : BitVec width) := by
  refine ⟨w.toNat, ?_⟩
  exact (holN2w_w2n w).symm

/-- Original `n2w_mod` (`wordsScript.sml:911`):
    `n2w (n MOD dimword) = n2w n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_mod" 911
  (words_as_type_indexed_bitvec)]
theorem holN2w_mod {width : Nat} [NeZero width] (n : Nat) :
    (BitVec.ofNat width (n % 2 ^ width) : BitVec width) =
      (BitVec.ofNat width n : BitVec width) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  exact Nat.mod_mod n (2 ^ width)

/-- Original `n2w_11` (`wordsScript.sml:920`):
    `(n2w m = n2w n) ⇔ (m MOD dimword = n MOD dimword)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_11" 920
  (words_as_type_indexed_bitvec)]
theorem holN2w_eq_iff {width : Nat} [NeZero width] (m n : Nat) :
    ((BitVec.ofNat width m : BitVec width) =
        (BitVec.ofNat width n : BitVec width)) ↔
      m % 2 ^ width = n % 2 ^ width := by
  rw [BitVec.toNat_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `ranged_word_nchotomy` (`wordsScript.sml:931`):
    `∀w, ∃n. w = n2w n ∧ n < dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "ranged_word_nchotomy" 931
  (words_as_type_indexed_bitvec)]
theorem holWord_rangedNchotomy {width : Nat} [NeZero width] (w : BitVec width) :
    ∃ n, w = (BitVec.ofNat width n : BitVec width) ∧ n < 2 ^ width := by
  refine ⟨w.toNat, ?_, w.isLt⟩
  exact (holN2w_w2n w).symm

/-- Original `n2w_dimword` (`wordsScript.sml:1000`):
    `n2w dimword = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_dimword" 1000
  (words_as_type_indexed_bitvec)]
theorem holN2w_dimword {width : Nat} [NeZero width] :
    (BitVec.ofNat width (2 ^ width) : BitVec width) = 0 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofNat]

/-- Original `NOT_UINTMAXw` (`wordsScript.sml:2796`):
    `w ≠ word_T ⇒ ∃i < dimindex, ¬(w ' i)`. -/
-- Proof length: HOL 3 lines; Lean 13 proof lines (about 4.3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "NOT_UINTMAXw" 2796
  (words_as_type_indexed_bitvec)]
theorem holWord_ne_allOnes_bit {width : Nat} [NeZero width] (w : BitVec width)
    (hw : w ≠ (BitVec.allOnes width : BitVec width)) :
    ∃ i, i < width ∧ ¬ (w.getLsbD i = true) := by
  by_cases h : ∃ i, i < width ∧ ¬ (w.getLsbD i = true)
  · exact h
  · exfalso
    apply hw
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbit : w.getLsbD i = true := by
      by_cases hb : w.getLsbD i = true
      · exact hb
      · exact absurd ⟨i, hi, hb⟩ h
    have halt := holWordT_bits i hi
    rw [halt]
    exact hbit

/-- Original `NOT_0w` (`wordsScript.sml:2804`):
    `w ≠ 0w ⇒ ∃i < dimindex, w ' i`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "NOT_0w" 2804
  (words_as_type_indexed_bitvec)]
theorem holWord_ne_zero_bit {width : Nat} [NeZero width] (w : BitVec width)
    (hw : w ≠ (0 : BitVec width)) :
    ∃ i, i < width ∧ w.getLsbD i = true := by
  by_cases h : ∃ i, i < width ∧ w.getLsbD i = true
  · exact h
  · exfalso
    apply hw
    apply (holWord_eq_zero w).mpr
    intro i hi hbit
    exact h ⟨i, hi, hbit⟩

/-- Original `dimindex_1_cases` (`wordsScript.sml:948`):
    `dimindex = 1 ⇒ a = 0w ∨ a = 1w`. -/
-- Proof length: HOL 4 lines; Lean 14 proof lines (about 3.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "dimindex_1_cases" 948
  (words_as_type_indexed_bitvec)]
theorem holWord_dimindex_one_cases {width : Nat} [NeZero width]
    (a : BitVec width) (h : width = 1) :
    a = (0 : BitVec width) ∨ a = (1 : BitVec width) := by
  by_cases hz : a = 0
  · exact Or.inl hz
  · right
    apply BitVec.eq_of_toNat_eq
    have ha : a.toNat < 2 ^ width := a.isLt
    have hne : a.toNat ≠ 0 := by
      intro ht
      apply hz
      apply BitVec.eq_of_toNat_eq
      simp [ht]
    subst h
    have ha' : a.toNat < 2 := by simpa using ha
    have h1 : a.toNat = 1 := by omega
    simpa using h1

/-- Original `mod_dimindex` (`wordsScript.sml:957`):
    `n MOD dimindex < dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "mod_dimindex" 957
  (word_dimension_as_width := width)]
theorem holMod_dimindex (width : Nat) [NeZero width] (n : Nat) :
    n % width < 2 ^ width := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hm := Nat.mod_lt n hpos
  have hp : width < 2 ^ width := Nat.lt_two_pow_self
  omega

/-- Original `word_2comp_dimindex_1` (`wordsScript.sml:1005`):
    `dimindex = 1 ⇒ -w = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_2comp_dimindex_1" 1005
  (words_as_type_indexed_bitvec)]
theorem holWordNeg_dimindex_one {width : Nat} [NeZero width]
    (w : BitVec width) (h : width = 1) :
    -w = w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_neg]
  subst h
  have hw : w.toNat < 2 := by simpa using w.isLt
  have hcases : w.toNat = 0 ∨ w.toNat = 1 := by omega
  cases hcases with
  | inl h0 => simp [h0]
  | inr h1 => simp [h1]

/-- Original `WORD_SUB` (`wordsScript.sml:3219`):
    `-w + v = v - w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_SUB" 3219
  (words_as_type_indexed_bitvec)]
theorem holWordSub_eq_neg_add {width : Nat} [NeZero width]
    (v w : BitVec width) :
    -w + v = v - w := by
  rw [BitVec.sub_eq_add_neg, BitVec.add_comm (-w) v]

/-- Exact HOL `word_nand_def` (`wordsScript.sml:152-154`):
`word_nand v w = FCP i. ~(v ' i ∧ w ' i)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_nand_def" 152
  (words_as_type_indexed_bitvec)]
def holWordNand {width : Nat} [NeZero width] (v w : BitVec width) : BitVec width :=
  holFcpWord (fun i => !(v.getLsbD i && w.getLsbD i))

/-- Exact HOL `word_nor_def` (`wordsScript.sml:157-159`):
`word_nor v w = FCP i. ~(v ' i ∨ w ' i)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_nor_def" 157
  (words_as_type_indexed_bitvec)]
def holWordNor {width : Nat} [NeZero width] (v w : BitVec width) : BitVec width :=
  holFcpWord (fun i => !(v.getLsbD i || w.getLsbD i))

/-- Exact HOL `word_xnor_def` (`wordsScript.sml:162-164`):
`word_xnor v w = FCP i. v ' i = w ' i`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_xnor_def" 162
  (words_as_type_indexed_bitvec)]
def holWordXnor {width : Nat} [NeZero width] (v w : BitVec width) : BitVec width :=
  holFcpWord (fun i => decide (v.getLsbD i = w.getLsbD i))

/-- Original `WORD_NAND_NOT_AND` (`wordsScript.sml:1480`):
    `a ~&& b = ~(a && b)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NAND_NOT_AND" 1480
  (words_as_type_indexed_bitvec)]
theorem holWordNand_not_and {width : Nat} [NeZero width] (a b : BitVec width) :
    holWordNand a b = ~~~(a &&& b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordNand, getLsbD_holFcpWord, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_not, BitVec.getLsbD_and]

/-- Original `WORD_NOR_NOT_OR` (`wordsScript.sml:1485`):
    `a ~|| b = ~(a || b)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOR_NOT_OR" 1485
  (words_as_type_indexed_bitvec)]
theorem holWordNor_not_or {width : Nat} [NeZero width] (a b : BitVec width) :
    holWordNor a b = ~~~(a ||| b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordNor, getLsbD_holFcpWord, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_not, BitVec.getLsbD_or]

/-- Original `WORD_XNOR_NOT_XOR` (`wordsScript.sml:1490`):
    `a ~?? b = ~(a ?? b)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_XNOR_NOT_XOR" 1490
  (words_as_type_indexed_bitvec)]
theorem holWordXnor_not_xor {width : Nat} [NeZero width] (a b : BitVec width) :
    holWordXnor a b = ~~~(a ^^^ b) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordXnor, getLsbD_holFcpWord, hi, decide_true, Bool.true_and,
    BitVec.getLsbD_not, BitVec.getLsbD_xor]
  cases a.getLsbD i
  all_goals cases b.getLsbD i
  all_goals simp

private theorem getLsbD_rotateRight_eq {width : Nat} [NeZero width]
    (x : BitVec width) (n i : Nat) (hi : i < width) :
    (x.rotateRight n).getLsbD i = x.getLsbD ((i + n) % width) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hn : n % width < width := Nat.mod_lt _ hpos
  rw [BitVec.getLsbD_rotateRight]
  by_cases h : i < width - n % width
  · have hmod : (i + n) % width = n % width + i := by
      rw [← Nat.add_mod_mod i n width]
      have hlt : i + n % width < width := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp [h, hmod]
  · have hge : width - n % width ≤ i := Nat.le_of_not_lt h
    have hd : i - (width - n % width) < width := by omega
    have hmod : (i + n) % width = i - (width - n % width) := by
      rw [← Nat.add_mod_mod i n width]
      rw [show i + n % width = (i - (width - n % width)) + width by omega]
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hd
    simp [h, hmod, hi]

private theorem getLsbD_rotateLeft_eq {width : Nat} [NeZero width]
    (x : BitVec width) (n i : Nat) (hi : i < width) :
    (x.rotateLeft n).getLsbD i =
      x.getLsbD ((i + (width - n % width)) % width) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hn : n % width < width := Nat.mod_lt _ hpos
  rw [BitVec.getLsbD_rotateLeft]
  by_cases h : i < n % width
  · have hmod : (i + (width - n % width)) % width =
        width - n % width + i := by
      have hlt : i + (width - n % width) < width := by omega
      rw [Nat.mod_eq_of_lt hlt]
      omega
    simp [h, hmod]
  · have hge : n % width ≤ i := Nat.le_of_not_lt h
    have hd : i - n % width < width := by omega
    have hmod : (i + (width - n % width)) % width = i - n % width := by
      rw [show i + (width - n % width) = (i - n % width) + width by omega]
      rw [Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hd
    simp [h, hmod, hi]

private theorem rotateIndex_mod {width : Nat} [NeZero width]
    (n i : Nat) (hi : i < width) :
    (i + n + (width - n % width)) % width = i := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hn := Nat.div_add_mod n width
  have hr : n % width < width := Nat.mod_lt n hpos
  have hsum : i + n + (width - n % width) =
      i + width * (n / width + 1) := by
    have hmul : width * (n / width + 1) = width * (n / width) + width := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [hsum, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]

/-- Original `ROR_ADD` (`wordsScript.sml:3444`):
    `w #>> m #>> n = w #>> (m + n)`. -/
-- Proof length: HOL 1 line; Lean 12 proof lines + 18 helper lines (about 30x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ROR_ADD" 3444
  (words_as_type_indexed_bitvec)]
theorem holWordRor_add {width : Nat} [NeZero width] (w : BitVec width)
    (m n : Nat) :
    (w.rotateRight m).rotateRight n = w.rotateRight (m + n) := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotateRight_eq _ n i hi]
  rw [getLsbD_rotateRight_eq w m ((i + n) % width) (Nat.mod_lt _ hpos)]
  rw [getLsbD_rotateRight_eq w (m + n) i hi]
  have hidx : ((i + n) % width + m) % width =
      (i + (m + n)) % width := by
    rw [Nat.mod_add_mod]
    congr 1
    omega
  rw [hidx]

/-- Original `ROR_ROL` (`wordsScript.sml:3519`):
    `(w #>> n #<< n = w) ∧ (w #<< n #>> n = w)`. -/
-- Proof length: HOL 10 lines; Lean 21 proof lines + 44 helper lines (about 6.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ROR_ROL" 3519
  (words_as_type_indexed_bitvec)]
theorem holWordRor_rol {width : Nat} [NeZero width] (w : BitVec width)
    (n : Nat) :
    (w.rotateRight n).rotateLeft n = w ∧
      (w.rotateLeft n).rotateRight n = w := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_rotateLeft_eq _ n i hi,
      getLsbD_rotateRight_eq w n ((i + (width - n % width)) % width)
        (Nat.mod_lt _ hpos)]
    have hidx : (((i + (width - n % width)) % width + n) % width) = i := by
      rw [Nat.mod_add_mod]
      have hsum : i + (width - n % width) + n =
          i + n + (width - n % width) := by omega
      rw [hsum, rotateIndex_mod n i hi]
    rw [hidx]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [getLsbD_rotateRight_eq _ n i hi,
      getLsbD_rotateLeft_eq w n ((i + n) % width) (Nat.mod_lt _ hpos)]
    have hidx : (((i + n) % width) + (width - n % width)) % width = i := by
      rw [Nat.mod_add_mod]
      exact rotateIndex_mod n i hi
    rw [hidx]

private theorem holWordBits_zero_toNat_mod {width : Nat} [NeZero width]
    (n : Nat) (hn : 0 < n) (hnw : n < width) (a : BitVec width) :
    (holWordBits (n - 1) 0 a).toNat % 2 ^ n = a.toNat % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < n
  · simp only [hi, decide_true, Bool.true_and]
    rw [BitVec.testBit_toNat, BitVec.testBit_toNat]
    simp only [holWordBits, getLsbD_holFcpWord, Nat.add_zero]
    have hiw : i < width := by omega
    have hle : i ≤ min (n - 1) (width - 1) := by omega
    simp [hiw, hle]
  · simp [hi]

private theorem holWordBits_add_getLsbD {width : Nat} [NeZero width]
    (n : Nat) (hn0 : 0 < n) (hnw : n < width) (a b : BitVec width) :
    (holWordBits (n - 1) 0 a + holWordBits (n - 1) 0 b).getLsbD n =
      BitVec.carry n a b false := by
  rw [BitVec.getLsbD_add hnw]
  have ha0 : (holWordBits (n - 1) 0 a).getLsbD n = false := by
    simp [holWordBits, getLsbD_holFcpWord, Nat.add_zero,
      show ¬ (n ≤ min (n - 1) (width - 1)) by omega]
  have hb0 : (holWordBits (n - 1) 0 b).getLsbD n = false := by
    simp [holWordBits, getLsbD_holFcpWord, Nat.add_zero,
      show ¬ (n ≤ min (n - 1) (width - 1)) by omega]
  rw [ha0, hb0]
  simp only [Bool.false_xor]
  have ha := holWordBits_zero_toNat_mod n hn0 hnw a
  have hb := holWordBits_zero_toNat_mod n hn0 hnw b
  simp [BitVec.carry, ha, hb]

/-- Original `WORD_ADD_BIT` (`wordsScript.sml:3305`):
    bit `n` of a word addition is the low-bit sum with carry. -/
-- Proof length: HOL 8 lines; Lean 12 proof lines + 23 helper lines (about 4.4x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_ADD_BIT" 3305
  (words_as_type_indexed_bitvec)]
theorem holWordAdd_bit {width : Nat} [NeZero width] (n : Nat)
    (a b : BitVec width) (hn : n < width) :
    (a + b).getLsbD n =
      if n = 0 then a.getLsbD 0 ^^ b.getLsbD 0
      else if (holWordBits (n - 1) 0 a +
          holWordBits (n - 1) 0 b).getLsbD n then
        decide (a.getLsbD n = b.getLsbD n)
      else a.getLsbD n ^^ b.getLsbD n := by
  rw [BitVec.getLsbD_add hn]
  by_cases hn0 : n = 0
  · subst n
    simp [BitVec.carry_zero]
  · rw [holWordBits_add_getLsbD n (Nat.pos_of_ne_zero hn0) hn a b]
    rw [ite_eq_right hn0]
    cases hc : BitVec.carry n a b false
    · simp
    · simp
      cases ha : a.getLsbD n
      all_goals cases hb : b.getLsbD n
      all_goals simp

private theorem rotateLeft_eq_rotateRight {width : Nat} [NeZero width]
    (x : BitVec width) (n : Nat) :
    x.rotateLeft n = x.rotateRight (width - n % width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_rotateLeft_eq x n i hi,
    getLsbD_rotateRight_eq x (width - n % width) i hi]

private theorem rotateLeft_add_index {width : Nat} [NeZero width] (m n : Nat) :
    ((width - m % width) + (width - n % width)) % width =
      (width - (m + n) % width) % width := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hm : m % width < width := Nat.mod_lt m hpos
  have hn : n % width < width := Nat.mod_lt n hpos
  have hmn : (m + n) % width = (m % width + n % width) % width := by
    rw [Nat.add_mod]
  rw [hmn]
  by_cases h0 : m % width + n % width = 0
  · have hr : m % width = 0 := by omega
    have hs : n % width = 0 := by omega
    rw [hr, hs]
    simp
  · rcases Nat.lt_or_ge (m % width + n % width) width with hlt | hge
    · have hmod : (m % width + n % width) % width =
          m % width + n % width := Nat.mod_eq_of_lt hlt
      rw [hmod]
      have hL : (width - m % width) + (width - n % width) =
          (width - (m % width + n % width)) + width := by omega
      rw [hL, Nat.add_mod_right]
    · have hdlt : m % width + n % width - width < width := by omega
      have hmod : (m % width + n % width) % width =
          m % width + n % width - width := by
        rw [Nat.mod_eq_sub_mod hge]
        exact Nat.mod_eq_of_lt hdlt
      rw [hmod]
      have hL : (width - m % width) + (width - n % width) =
          width - (m % width + n % width - width) := by omega
      rw [hL]

/-- Original `ROL_ADD` (`wordsScript.sml:3592`):
    `w #<< m #<< n = w #<< (m + n)`. -/
-- Proof length: HOL 7 lines; Lean 6 proof lines + 66 helper lines (about 10.3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ROL_ADD" 3592
  (words_as_type_indexed_bitvec)]
theorem holWordRol_add {width : Nat} [NeZero width] (w : BitVec width)
    (m n : Nat) :
    (w.rotateLeft m).rotateLeft n = w.rotateLeft (m + n) := by
  rw [rotateLeft_eq_rotateRight (w.rotateLeft m) n,
    rotateLeft_eq_rotateRight w m,
    rotateLeft_eq_rotateRight w (m + n)]
  rw [holWordRor_add]
  rw [BitVec.rotateRight, BitVec.rotateRight]
  rw [rotateLeft_add_index m n]

/-- Original `ROR_BITWISE` (`wordsScript.sml:3873`): right rotation
    distributes over and, or and xor. -/
-- Proof length: HOL 1 line; Lean 20 proof lines + 18 helper lines (about 38x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ROR_BITWISE" 3873
  (words_as_type_indexed_bitvec)]
theorem holWordRor_bitwise {width : Nat} [NeZero width] :
    (∀ (n : Nat) (v w : BitVec width),
      (w.rotateRight n) &&& (v.rotateRight n) =
        (w &&& v).rotateRight n) ∧
    (∀ (n : Nat) (v w : BitVec width),
      (w.rotateRight n) ||| (v.rotateRight n) =
        (w ||| v).rotateRight n) ∧
    (∀ (n : Nat) (v w : BitVec width),
      (w.rotateRight n) ^^^ (v.rotateRight n) =
        (w ^^^ v).rotateRight n) := by
  constructor
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, getLsbD_rotateRight_eq w n i hi,
      getLsbD_rotateRight_eq v n i hi,
      getLsbD_rotateRight_eq (w &&& v) n i hi, BitVec.getLsbD_and]
  constructor
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, getLsbD_rotateRight_eq w n i hi,
      getLsbD_rotateRight_eq v n i hi,
      getLsbD_rotateRight_eq (w ||| v) n i hi, BitVec.getLsbD_or]
  · intro n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, getLsbD_rotateRight_eq w n i hi,
      getLsbD_rotateRight_eq v n i hi,
      getLsbD_rotateRight_eq (w ^^^ v) n i hi, BitVec.getLsbD_xor]

/-- Original `ROL_BITWISE` (`wordsScript.sml:3881`): left rotation
    distributes over and, or and xor.  The three HOL conjuncts carry
    independent word dimensions. -/
-- Proof length: HOL 1 line; Lean 20 proof lines + 17 helper lines (about 37x).
@[hol "HOL/src/n-bit/wordsScript.sml" "ROL_BITWISE" 3881
  (words_as_type_indexed_bitvec)]
theorem holWordRol_bitwise :
    (∀ {widthA : Nat} [NeZero widthA] (n : Nat) (v w : BitVec widthA),
      (w.rotateLeft n) &&& (v.rotateLeft n) = (w &&& v).rotateLeft n) ∧
    (∀ {widthB : Nat} [NeZero widthB] (n : Nat) (v w : BitVec widthB),
      (w.rotateLeft n) ||| (v.rotateLeft n) = (w ||| v).rotateLeft n) ∧
    (∀ {widthC : Nat} [NeZero widthC] (n : Nat) (v w : BitVec widthC),
      (w.rotateLeft n) ^^^ (v.rotateLeft n) = (w ^^^ v).rotateLeft n) := by
  constructor
  · intro widthA _ n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, getLsbD_rotateLeft_eq w n i hi,
      getLsbD_rotateLeft_eq v n i hi,
      getLsbD_rotateLeft_eq (w &&& v) n i hi, BitVec.getLsbD_and]
  constructor
  · intro widthB _ n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_or, getLsbD_rotateLeft_eq w n i hi,
      getLsbD_rotateLeft_eq v n i hi,
      getLsbD_rotateLeft_eq (w ||| v) n i hi, BitVec.getLsbD_or]
  · intro widthC _ n v w
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, getLsbD_rotateLeft_eq w n i hi,
      getLsbD_rotateLeft_eq v n i hi,
      getLsbD_rotateLeft_eq (w ^^^ v) n i hi, BitVec.getLsbD_xor]

/-- Original `WORD_LOWER_TRANS` (`wordsScript.sml:4751`):
    `a <+ b ∧ b <+ c ⇒ a <+ c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_TRANS" 4751
  (words_as_type_indexed_bitvec)]
theorem holWordLowerTrans {width : Nat} [NeZero width] (a b c : BitVec width)
    (h : a < b ∧ b < c) : a < c := by
  obtain ⟨hab, hbc⟩ := h
  rw [BitVec.lt_def] at hab hbc ⊢
  omega

/-- Original `WORD_LOWER_EQ_LOWER_TRANS` (`wordsScript.sml:4763`):
    `a <=+ b ∧ b <+ c ⇒ a <+ c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_EQ_LOWER_TRANS" 4763
  (words_as_type_indexed_bitvec)]
theorem holWordLowerEqLowerTrans {width : Nat} [NeZero width]
    (a b c : BitVec width) (h : a ≤ b ∧ b < c) : a < c := by
  obtain ⟨hab, hbc⟩ := h
  rw [BitVec.le_def] at hab
  rw [BitVec.lt_def] at hbc ⊢
  omega

/-- Original `WORD_LOWER_LOWER_EQ_TRANS` (`wordsScript.sml:4769`):
    `a <+ b ∧ b <=+ c ⇒ a <+ c`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_LOWER_EQ_TRANS" 4769
  (words_as_type_indexed_bitvec)]
theorem holWordLowerLowerEqTrans {width : Nat} [NeZero width]
    (a b c : BitVec width) (h : a < b ∧ b ≤ c) : a < c := by
  obtain ⟨hab, hbc⟩ := h
  rw [BitVec.lt_def] at hab ⊢
  rw [BitVec.le_def] at hbc
  omega

/-- Original `WORD_LOWER_EQ_CASES` (`wordsScript.sml:4775`):
    `a <=+ b ∨ b <=+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_EQ_CASES" 4775
  (words_as_type_indexed_bitvec)]
theorem holWordLowerEqCases {width : Nat} [NeZero width]
    (a b : BitVec width) : a ≤ b ∨ b ≤ a :=
  BitVec.le_total a b

/-- Original `WORD_LOWER_CASES` (`wordsScript.sml:4781`):
    `a <+ b ∨ b <=+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_CASES" 4781
  (words_as_type_indexed_bitvec)]
theorem holWordLowerCases {width : Nat} [NeZero width]
    (a b : BitVec width) : a < b ∨ b ≤ a := by
  rw [BitVec.lt_def, BitVec.le_def]
  omega

/-- Original `WORD_LOWER_CASES_IMP` (`wordsScript.sml:4787`):
    `¬(a <+ b) ∧ a ≠ b ⇒ b <+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_CASES_IMP" 4787
  (words_as_type_indexed_bitvec)]
theorem holWordLowerCasesImp {width : Nat} [NeZero width]
    (a b : BitVec width) (h : ¬ (a < b) ∧ a ≠ b) : b < a := by
  obtain ⟨hlt, hne⟩ := h
  rw [BitVec.lt_def] at hlt ⊢
  have hneNat : a.toNat ≠ b.toNat := by
    intro heq
    exact hne (BitVec.eq_of_toNat_eq heq)
  omega

/-- Original `WORD_LOWER_ANTISYM` (`wordsScript.sml:4793`):
    `¬(a <+ b ∧ b <+ a)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_ANTISYM" 4793
  (words_as_type_indexed_bitvec)]
theorem holWordLowerAntisym {width : Nat} [NeZero width]
    (a b : BitVec width) : ¬ (a < b ∧ b < a) := by
  intro h
  obtain ⟨hab, hba⟩ := h
  rw [BitVec.lt_def] at hab hba
  omega

/-- Original `WORD_LOWER_EQ_ANTISYM` (`wordsScript.sml:4799`):
    `¬(a <+ b ∧ b <=+ a)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_EQ_ANTISYM" 4799
  (words_as_type_indexed_bitvec)]
theorem holWordLowerEqAntisym {width : Nat} [NeZero width]
    (a b : BitVec width) : ¬ (a < b ∧ b ≤ a) := by
  intro h
  obtain ⟨hab, hba⟩ := h
  rw [BitVec.lt_def] at hab
  rw [BitVec.le_def] at hba
  omega

/-- Original `WORD_LOWER_EQ_REFL` (`wordsScript.sml:4805`):
    `a <=+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_EQ_REFL" 4805
  (words_as_type_indexed_bitvec)]
theorem holWordLowerEqRefl {width : Nat} [NeZero width]
    (a : BitVec width) : a ≤ a :=
  BitVec.le_refl a

/-- Original `WORD_LOWER_EQUAL_ANTISYM` (`wordsScript.sml:4811`):
    `a <=+ b ∧ b <=+ a ⇒ a = b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_EQUAL_ANTISYM" 4811
  (words_as_type_indexed_bitvec)]
theorem holWordLowerEqualAntisym {width : Nat} [NeZero width]
    (a b : BitVec width) (h : a ≤ b ∧ b ≤ a) : a = b := by
  obtain ⟨hab, hba⟩ := h
  rw [BitVec.le_def] at hab hba
  apply BitVec.eq_of_toNat_eq
  omega

/-- Original `WORD_LOWER_IMP_LOWER_OR_EQ` (`wordsScript.sml:4817`):
    `a <+ b ⇒ a <=+ b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_IMP_LOWER_OR_EQ" 4817
  (words_as_type_indexed_bitvec)]
theorem holWordLowerImpLowerOrEq {width : Nat} [NeZero width]
    (a b : BitVec width) (h : a < b) : a ≤ b := by
  rw [BitVec.lt_def] at h
  rw [BitVec.le_def]
  omega

/-- Original `WORD_LOWER_REFL` (`wordsScript.sml:4823`):
    `¬(a <+ a)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_REFL" 4823
  (words_as_type_indexed_bitvec)]
theorem holWordLowerRefl {width : Nat} [NeZero width]
    (a : BitVec width) : ¬ (a < a) :=
  BitVec.lt_irrefl a

/-- Original `WORD_LOWER_LOWER_CASES` (`wordsScript.sml:4829`):
    `a = b ∨ a <+ b ∨ b <+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_LOWER_CASES" 4829
  (words_as_type_indexed_bitvec)]
theorem holWordLowerLowerCases {width : Nat} [NeZero width]
    (a b : BitVec width) : a = b ∨ a < b ∨ b < a := by
  rcases BitVec.lt_trichotomy a b with hab | heq | hba
  · exact Or.inr (Or.inl hab)
  · exact Or.inl heq
  · exact Or.inr (Or.inr hba)

/-- Original `WORD_NOT_HIGHER` (`wordsScript.sml:4835`):
    `¬(a >+ b) ⇔ a <=+ b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_HIGHER" 4835
  (words_as_type_indexed_bitvec)]
theorem holWordNotHigher {width : Nat} [NeZero width]
    (a b : BitVec width) : ¬ (a > b) ↔ a ≤ b := by
  rw [gt_iff_lt, BitVec.not_lt]

/-- Original `WORD_LOWER_NOT_EQ` (`wordsScript.sml:4839`):
    `a <+ b ⇒ a ≠ b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_NOT_EQ" 4839
  (words_as_type_indexed_bitvec)]
theorem holWordLowerNotEq {width : Nat} [NeZero width]
    (a b : BitVec width) (h : a < b) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact BitVec.lt_irrefl b h

/-- Original `WORD_NOT_LOWER_EQ` (`wordsScript.sml:4845`):
    `a = b ⇒ ¬(a <+ b)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_LOWER_EQ" 4845
  (words_as_type_indexed_bitvec)]
theorem holWordNotLowerEq {width : Nat} [NeZero width]
    (a b : BitVec width) (h : a = b) : ¬ (a < b) := by
  rw [h]
  exact BitVec.lt_irrefl b

/-- Original `WORD_HIGHER` (`wordsScript.sml:4727`): `a >+ b ⇔ b <+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_HIGHER" 4727
  (words_as_type_indexed_bitvec)]
theorem holWordHigher {width : Nat} [NeZero width]
    (a b : BitVec width) : a > b ↔ b < a :=
  Iff.rfl

/-- Original `WORD_HIGHER_EQ` (`wordsScript.sml:4731`): `a >=+ b ⇔ b <=+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_HIGHER_EQ" 4731
  (words_as_type_indexed_bitvec)]
theorem holWordHigherEq {width : Nat} [NeZero width]
    (a b : BitVec width) : a ≥ b ↔ b ≤ a :=
  Iff.rfl

/-- Original `WORD_NOT_LOWER` (`wordsScript.sml:4735`):
    `¬(a <+ b) ⇔ b <=+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_LOWER" 4735
  (words_as_type_indexed_bitvec)]
theorem holWordNotLower {width : Nat} [NeZero width]
    (a b : BitVec width) : ¬ (a < b) ↔ b ≤ a :=
  BitVec.not_lt

/-- Original `WORD_NOT_LOWER_EQUAL` (`wordsScript.sml:4739`):
    `¬(a <=+ b) ⇔ b <+ a`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_NOT_LOWER_EQUAL" 4739
  (words_as_type_indexed_bitvec)]
theorem holWordNotLowerEqual {width : Nat} [NeZero width]
    (a b : BitVec width) : ¬ (a ≤ b) ↔ b < a :=
  BitVec.not_le

/-- Original `WORD_LOWER_OR_EQ` (`wordsScript.sml:4743`):
    `a <=+ b ⇔ a <+ b ∨ a = b`. -/
-- Proof length: HOL 1 line; Lean 16 proof lines (about 16x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LOWER_OR_EQ" 4743
  (words_as_type_indexed_bitvec)]
theorem holWordLowerOrEq {width : Nat} [NeZero width]
    (a b : BitVec width) : a ≤ b ↔ a < b ∨ a = b := by
  constructor
  · intro hle
    by_cases hlt : a < b
    · exact Or.inl hlt
    · right
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.le_def] at hle
      rw [BitVec.lt_def] at hlt
      omega
  · intro h
    rcases h with hlt | heq
    · rw [BitVec.le_def]
      rw [BitVec.lt_def] at hlt
      omega
    · subst heq
      exact BitVec.le_refl a

/-- Original `WORD_HIGHER_OR_EQ` (`wordsScript.sml:4747`):
    `a >=+ b ⇔ a >+ b ∨ a = b`. -/
-- Proof length: HOL 1 line; Lean 16 proof lines (about 16x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_HIGHER_OR_EQ" 4747
  (words_as_type_indexed_bitvec)]
theorem holWordHigherOrEq {width : Nat} [NeZero width]
    (a b : BitVec width) : a ≥ b ↔ a > b ∨ a = b := by
  constructor
  · intro hge
    by_cases hgt : a > b
    · exact Or.inl hgt
    · right
      apply BitVec.eq_of_toNat_eq
      rw [ge_iff_le, BitVec.le_def] at hge
      rw [gt_iff_lt, BitVec.lt_def] at hgt
      omega
  · intro h
    rcases h with hgt | heq
    · rw [ge_iff_le, BitVec.le_def]
      rw [gt_iff_lt, BitVec.lt_def] at hgt
      omega
    · subst heq
      exact BitVec.le_refl a

/-- Original `WORD_0_LS` (`wordsScript.sml:4921`): `0w <=+ w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_0_LS" 4921
  (words_as_type_indexed_bitvec)]
theorem holWordZero_le {width : Nat} [NeZero width] (w : BitVec width) :
    (0 : BitVec width) ≤ w := by
  rw [BitVec.le_def]
  change (0 : Nat) ≤ w.toNat
  exact Nat.zero_le w.toNat

/-- Original `WORD_LS_T` (`wordsScript.sml:4926`): `w <=+ UINT_MAXw`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LS_T" 4926
  (words_as_type_indexed_bitvec)]
theorem holWordLe_allOnes {width : Nat} [NeZero width] (w : BitVec width) :
    w ≤ (BitVec.allOnes width : BitVec width) := by
  rw [BitVec.le_def, BitVec.toNat_allOnes]
  omega

/-- Original `WORD_LS_word_0` (`wordsScript.sml:5042`):
    `n <=+ 0w ⇔ n = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LS_word_0" 5042
  (words_as_type_indexed_bitvec)]
theorem holWordLe_zero_iff {width : Nat} [NeZero width]
    (n : BitVec width) : n ≤ 0 ↔ n = 0 := by
  rw [BitVec.le_def]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    exact Nat.le_zero.mp h
  · intro h
    subst h
    simp

/-- Original `WORD_LO_word_0` (`wordsScript.sml:5046`):
    `(∀n. 0w <+ n ⇔ n ≠ 0w) ∧ ∀n. ¬(n <+ 0w)`.  The two conjuncts
    carry independent word dimensions. -/
-- Proof length: HOL 2 lines; Lean 21 proof lines (about 10.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LO_word_0" 5046
  (words_as_type_indexed_bitvec)]
theorem holWordLt_zero_iff :
    (∀ {widthA : Nat} [NeZero widthA] (n : BitVec widthA),
      (0 : BitVec widthA) < n ↔ n ≠ 0) ∧
    (∀ {widthB : Nat} [NeZero widthB] (n : BitVec widthB),
      ¬ (n < (0 : BitVec widthB))) := by
  constructor
  · intro widthA _ n
    rw [BitVec.lt_def]
    change (0 : Nat) < n.toNat ↔ n ≠ 0
    constructor
    · intro h heq
      have hn : n.toNat = 0 := by
        rw [heq]
        simp
      omega
    · intro hne
      have hn : n.toNat ≠ 0 := by
        intro h0
        apply hne
        apply BitVec.eq_of_toNat_eq
        simpa [BitVec.toNat_zero] using h0
      omega
  · intro widthB _ n
    rw [BitVec.lt_def]
    change ¬ (n.toNat < (0 : Nat))
    omega

/-- Original `WORD_LS_word_T` (`wordsScript.sml:5620`):
    `(∀n. -1w <=+ n ⇔ n = -1w) ∧ ∀n. n <=+ -1w`.  The two conjuncts
    carry independent word dimensions. -/
-- Proof length: HOL 4 lines; Lean 15 proof lines (about 3.75x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LS_word_T" 5620
  (words_as_type_indexed_bitvec)]
theorem holWordLe_negOne_iff :
    (∀ {widthA : Nat} [NeZero widthA] (n : BitVec widthA),
      -(1 : BitVec widthA) ≤ n ↔ n = -(1 : BitVec widthA)) ∧
    (∀ {widthB : Nat} [NeZero widthB] (n : BitVec widthB),
      n ≤ -(1 : BitVec widthB)) := by
  constructor
  · intro widthA _ n
    have hmax : -(1 : BitVec widthA) = BitVec.allOnes widthA :=
      holWordNeg_one
    have hle := holWordLe_allOnes n
    rw [hmax]
    constructor
    · intro hge
      exact (BitVec.le_antisymm hge hle).symm
    · intro heq
      rw [heq]
      exact BitVec.le_refl _
  · intro widthB _ n
    rw [holWordNeg_one]
    exact holWordLe_allOnes n

/-- Original `WORD_LO_word_T` (`wordsScript.sml:5629`):
    `(∀n. ¬(-1w <+ n)) ∧ (∀n. n <+ -1w ⇔ n ≠ -1w)`.  The two
    conjuncts carry independent word dimensions. -/
-- Proof length: HOL 3 lines; Lean 22 proof lines (about 7.3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LO_word_T" 5629
  (words_as_type_indexed_bitvec)]
theorem holWordLt_negOne_iff :
    (∀ {widthA : Nat} [NeZero widthA] (n : BitVec widthA),
      ¬ (-(1 : BitVec widthA) < n)) ∧
    (∀ {widthB : Nat} [NeZero widthB] (n : BitVec widthB),
      n < -(1 : BitVec widthB) ↔ n ≠ -(1 : BitVec widthB)) := by
  constructor
  · intro widthA _ n
    rw [holWordNeg_one]
    exact BitVec.not_lt.mpr (holWordLe_allOnes n)
  · intro widthB _ n
    rw [holWordNeg_one]
    constructor
    · intro hlt heq
      rw [heq] at hlt
      exact BitVec.lt_irrefl _ hlt
    · intro hne
      have hle := holWordLe_allOnes n
      rw [BitVec.lt_def]
      rw [BitVec.le_def] at hle
      rw [BitVec.toNat_allOnes] at hle ⊢
      have hneNat : n.toNat ≠ 2 ^ widthB - 1 := by
        intro hEq
        apply hne
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_allOnes]
        exact hEq
      omega

/-- Original `word_ls_n2w` (`wordsScript.sml:5238`):
    `(n2w a <=+ n2w b) ⇔ a MOD dimword <= b MOD dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_ls_n2w" 5238
  (words_as_type_indexed_bitvec)]
theorem holWordLe_n2w {width : Nat} [NeZero width] (a b : Nat) :
    ((BitVec.ofNat width a : BitVec width) ≤
        (BitVec.ofNat width b : BitVec width)) ↔
      a % 2 ^ width ≤ b % 2 ^ width := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `word_hi_n2w` (`wordsScript.sml:5243`):
    `(n2w a >+ n2w b) ⇔ a MOD dimword > b MOD dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_hi_n2w" 5243
  (words_as_type_indexed_bitvec)]
theorem holWordHi_n2w {width : Nat} [NeZero width] (a b : Nat) :
    ((BitVec.ofNat width a : BitVec width) >
        (BitVec.ofNat width b : BitVec width)) ↔
      a % 2 ^ width > b % 2 ^ width := by
  rw [gt_iff_lt, BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `word_lo_n2w` (`wordsScript.sml:5248`):
    `(n2w a <+ n2w b) ⇔ a MOD dimword < b MOD dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lo_n2w" 5248
  (words_as_type_indexed_bitvec)]
theorem holWordLo_n2w {width : Nat} [NeZero width] (a b : Nat) :
    ((BitVec.ofNat width a : BitVec width) <
        (BitVec.ofNat width b : BitVec width)) ↔
      a % 2 ^ width < b % 2 ^ width := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `word_hs_n2w` (`wordsScript.sml:5253`):
    `(n2w a >=+ n2w b) ⇔ a MOD dimword >= b MOD dimword`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_hs_n2w" 5253
  (words_as_type_indexed_bitvec)]
theorem holWordHs_n2w {width : Nat} [NeZero width] (a b : Nat) :
    ((BitVec.ofNat width a : BitVec width) ≥
        (BitVec.ofNat width b : BitVec width)) ↔
      a % 2 ^ width ≥ b % 2 ^ width := by
  rw [ge_iff_le, BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `word_sub_w2n` (`wordsScript.sml:5832`):
    `y <=+ x ⇒ w2n (x - y) = w2n x - w2n y`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_sub_w2n" 5832
  (words_as_type_indexed_bitvec)]
theorem holWordSub_w2n {width : Nat} [NeZero width]
    (x y : BitVec width) (h : y ≤ x) :
    (x - y).toNat = x.toNat - y.toNat :=
  BitVec.toNat_sub_of_le h

/-- Exact HOL `word_modify_def` (`wordsScript.sml:265-266`):
`word_modify f w = FCP i. f i (w ' i)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_modify_def" 265
  (words_as_type_indexed_bitvec)]
def holWordModify {width : Nat} [NeZero width]
    (f : Nat → Bool → Bool) (w : BitVec width) : BitVec width :=
  holFcpWord (fun i => f i (w.getLsbD i))

/-- Original `WORD_MODIFY_BIT` (`wordsScript.sml:1932`):
    `i < dimindex ⇒ ((word_modify f w) ' i = f i (w ' i))`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MODIFY_BIT" 1932
  (words_as_type_indexed_bitvec)]
theorem holWordModify_bit {width : Nat} [NeZero width]
    (f : Nat → Bool → Bool) (w : BitVec width) (i : Nat)
    (hi : i < width) :
    (holWordModify f w).getLsbD i = f i (w.getLsbD i) := by
  rw [holWordModify, getLsbD_holFcpWord]
  simp [hi]

/-- Original `w2w` (`wordsScript.sml:1565`):
    `i < dimindex (:β) ⇒ ((w2w w : β word) ' i ⇔ i < dimindex (:α) ∧ w ' i)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w" 1565
  (words_as_type_indexed_bitvec)]
theorem holW2w {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth]
    (w : BitVec inWidth) (i : Nat) (hi : i < outWidth) :
    (w.setWidth outWidth : BitVec outWidth).getLsbD i =
      (decide (i < inWidth) && w.getLsbD i) := by
  rw [BitVec.getLsbD_setWidth]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hiw : i < inWidth
  · simp [hiw]
  · have hfalse := BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt hiw)
    simp [hiw, hfalse]

/-- Original `sw2sw` (`wordsScript.sml:1579`):
    `i < dimindex (:β) ⇒ ((sw2sw w : β word) ' i = ...)`. -/
-- Proof length: HOL 4 lines; Lean 6 proof lines + 4 helper lines (about 2.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw" 1579
  (words_as_type_indexed_bitvec)]
theorem holSw2sw {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth]
    (w : BitVec inWidth) (i : Nat) (hi : i < outWidth) :
    (w.signExtend outWidth : BitVec outWidth).getLsbD i =
      if i < inWidth ∨ outWidth < inWidth then w.getLsbD i
      else holWordMsb w := by
  rw [BitVec.getLsbD_signExtend]
  simp only [hi, decide_true, Bool.true_and, holWordMsb_eq_bitvecMsb]
  by_cases hlt : i < inWidth
  · simp [hlt]
  · have hnot : ¬ outWidth < inWidth := by omega
    simp [hlt, hnot]

/-- Original `sw2sw_id` (`wordsScript.sml:1605`):
    `(sw2sw w : α word) = w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw_id" 1605
  (words_as_type_indexed_bitvec)]
theorem holSw2sw_id {width : Nat} [NeZero width] (w : BitVec width) :
    (w.signExtend width : BitVec width) = w :=
  BitVec.signExtend_eq w

/-- Original `w2w_w2w` (`wordsScript.sml:1610`):
    `(w2w (w2w w : β word) : γ word) = w2w ((dimindex (:β) - 1 -- 0) w)`. -/
-- Proof length: HOL 5 lines; Lean 18 proof lines (about 3.6x).
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_w2w" 1610
  (words_as_type_indexed_bitvec)]
theorem holW2w_w2w {widthA : Nat} {widthB : Nat} {widthC : Nat}
    [NeZero widthA] [NeZero widthB] [NeZero widthC] (w : BitVec widthA) :
    ((w.setWidth widthB).setWidth widthC : BitVec widthC) =
      (holWordBits (widthB - 1) 0 w).setWidth widthC := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
    holWordBits, getLsbD_holFcpWord, Nat.add_zero]
  by_cases hB : i < widthB
  · by_cases hA : i < widthA
    · have hmin : i ≤ min (widthB - 1) (widthA - 1) := by
        have hposB : 0 < widthB := Nat.pos_of_ne_zero (NeZero.ne widthB)
        have hposA : 0 < widthA := Nat.pos_of_ne_zero (NeZero.ne widthA)
        omega
      simp [hB, hA, hmin]
    · have hfalse := BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt hA)
      simp [hB, hA, hfalse]
  · have hminfalse : ¬ i ≤ min (widthB - 1) (widthA - 1) := by
      have hposB : 0 < widthB := Nat.pos_of_ne_zero (NeZero.ne widthB)
      have := Nat.min_le_left (widthB - 1) (widthA - 1)
      omega
    simp [hB, hminfalse]

/-- Exact HOL `word_reverse_def` (`wordsScript.sml:261-262`):
`word_reverse w = FCP i. w ' (^HB - i)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_reverse_def" 261
  (words_as_type_indexed_bitvec)]
def holWordReverse {width : Nat} [NeZero width] (w : BitVec width) : BitVec width :=
  holFcpWord (fun i => w.getLsbD (width - 1 - i))

/-- Original `word_reverse_0` (`wordsScript.sml:5416`):
    `word_reverse 0w = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_reverse_0" 5416
  (words_as_type_indexed_bitvec)]
theorem holWordReverse_zero {width : Nat} [NeZero width] :
    holWordReverse (0 : BitVec width) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordReverse, getLsbD_holFcpWord]
  simp [hi]

/-- Original `word_reverse_word_T` (`wordsScript.sml:5422`):
    `word_reverse (-1w) = -1w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_reverse_word_T" 5422
  (words_as_type_indexed_bitvec)]
theorem holWordReverse_wordT {width : Nat} [NeZero width] :
    holWordReverse (-(1 : BitVec width)) = -(1 : BitVec width) := by
  rw [holWordNeg_one]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordReverse, getLsbD_holFcpWord]
  simp only [BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hlt : width - 1 - i < width := by omega
  simp [hlt]

/-- Original `sw2sw_word_T` (`wordsScript.sml:5432`):
    `(sw2sw (-1w : β word) : α word) = -1w`. -/
-- Proof length: HOL 1 line; Lean 12 proof lines (about 12x).
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw_word_T" 5432
  (words_as_type_indexed_bitvec)]
theorem holSw2sw_wordT {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] :
    ((-(1 : BitVec inWidth)).signExtend outWidth : BitVec outWidth) =
      -(1 : BitVec outWidth) := by
  rw [show (-(1 : BitVec inWidth)) = BitVec.allOnes inWidth from holWordNeg_one,
    show (-(1 : BitVec outWidth)) = BitVec.allOnes outWidth from holWordNeg_one]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  have hposIn : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
  have hmsb : (BitVec.allOnes inWidth : BitVec inWidth).msb = true :=
    BitVec.msb_allOnes hposIn
  simp only [hi, decide_true, Bool.true_and, hmsb, BitVec.getLsbD_allOnes]
  by_cases hIn : i < inWidth
  · simp [hIn]
  · simp [hIn]

/-- Original `sw2sw_0` (`wordsScript.sml:5428`):
    `(sw2sw (0w : α word) : β word) = 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw_0" 5428
  (words_as_type_indexed_bitvec)]
theorem holSw2sw_zero {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] :
    ((0 : BitVec inWidth).signExtend outWidth : BitVec outWidth) = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_signExtend]
  simp [hi]

/-- Original `sw2sw_w2w` (`wordsScript.sml:1658`):
    `sw2sw w = (if word_msb w then -1w << dimindex (:α) else 0w) || w2w w`. -/
-- Proof length: HOL 4 lines; Lean 20 proof lines (about 5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw_w2w" 1658
  (words_as_type_indexed_bitvec)]
theorem holSw2sw_w2w {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (w : BitVec inWidth) :
    (w.signExtend outWidth : BitVec outWidth) =
      (if holWordMsb w then (-(1 : BitVec outWidth)) <<< inWidth
        else (0 : BitVec outWidth)) ||| (w.setWidth outWidth) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holSw2sw (outWidth := outWidth) w i hi]
  rw [BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  by_cases hIn : i < inWidth
  · rw [ite_eq_left (Or.inl hIn)]
    by_cases hmsb : holWordMsb w
    · rw [ite_eq_left hmsb]
      simp [hi, hIn]
    · rw [ite_eq_right hmsb]
      simp [hIn, hi]
  · have hnot : ¬ (i < inWidth ∨ outWidth < inWidth) := by omega
    rw [ite_eq_right hnot]
    have hfalse := BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt hIn)
    by_cases hmsb : holWordMsb w
    · rw [ite_eq_left hmsb]
      rw [holWordNeg_one]
      simp [hmsb, hi, hIn, hfalse]
    · rw [ite_eq_right hmsb]
      simp [hmsb, hfalse]

/-- Original `sw2sw_w2w_add` (`wordsScript.sml:3284`):
    `sw2sw w = (if word_msb w then -1w << dimindex (:α) else 0w) + w2w w`. -/
-- Proof length: HOL 6 lines; Lean 18 proof lines (about 3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw_w2w_add" 3284
  (words_as_type_indexed_bitvec)]
theorem holSw2sw_w2w_add {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (w : BitVec inWidth) :
    (w.signExtend outWidth : BitVec outWidth) =
      (if holWordMsb w then (-(1 : BitVec outWidth)) <<< inWidth
        else (0 : BitVec outWidth)) + (w.setWidth outWidth) := by
  have hdisj :
      (if holWordMsb w then (-(1 : BitVec outWidth)) <<< inWidth
        else (0 : BitVec outWidth)) &&& (w.setWidth outWidth) = 0 := by
    apply (holWord_eq_zero _).mpr
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    simp only [hi, decide_true, Bool.true_and]
    by_cases hmsb : holWordMsb w
    · rw [ite_eq_left hmsb]
      rw [holWordNeg_one]
      by_cases hIn : i < inWidth
      · simp [hi, hIn]
      · have hfalse := BitVec.getLsbD_of_ge w i (Nat.le_of_not_lt hIn)
        simp [hfalse]
    · rw [ite_eq_right hmsb]
      simp
  rw [holWordAdd_or _ _ hdisj]
  exact holSw2sw_w2w w

private theorem holWordReverse_reverse {width : Nat} [NeZero width]
    (w : BitVec width) :
    holWordReverse (holWordReverse w) = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordReverse, getLsbD_holFcpWord]
  simp only [hi, decide_true, Bool.true_and]
  rw [holWordReverse, getLsbD_holFcpWord]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hi1 : width - 1 - i < width := by omega
  simp only [hi1, decide_true, Bool.true_and]
  have hidx : width - 1 - (width - 1 - i) = i := by omega
  rw [hidx]

private theorem holWordReverse_lsl {width : Nat} [NeZero width]
    (w : BitVec width) (n : Nat) :
    holWordReverse (w <<< n) = (holWordReverse w) >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_ushiftRight]
  simp only [holWordReverse, getLsbD_holFcpWord]
  simp only [hi, decide_true, Bool.true_and]
  rw [BitVec.getLsbD_shiftLeft]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hiw : width - 1 - i < width := by omega
  simp only [hiw, decide_true, Bool.true_and]
  have hni : n + i = i + n := by omega
  rw [hni]
  by_cases h : i + n < width
  · have hnot : ¬ (width - 1 - i < n) := by omega
    have hidx : width - 1 - i - n = width - 1 - (i + n) := by omega
    simp [h, hnot, hidx]
  · have hlt : width - 1 - i < n := by omega
    simp [h, hlt]

private theorem holWordReverse_lsr {width : Nat} [NeZero width]
    (w : BitVec width) (n : Nat) :
    holWordReverse (w >>> n) = (holWordReverse w) <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordReverse, getLsbD_holFcpWord, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  simp only [hi, decide_true, Bool.true_and]
  by_cases h : i < n
  · have hge : width ≤ n + (width - 1 - i) := by
      have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
      omega
    have hfalse := BitVec.getLsbD_of_ge w (n + (width - 1 - i)) hge
    simp [h, hfalse]
  · have hnot : ¬ (i < n) := h
    have hle : n ≤ i := Nat.le_of_not_lt h
    have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
    have hiw : width - 1 - i + n < width := by omega
    have hsub : i - n < width := by omega
    have hidx : width - 1 - (i - n) = width - 1 - i + n := by omega
    have hidxL : n + (width - 1 - i) = width - 1 - i + n := by omega
    rw [hidxL]
    simp [hnot, hiw, hsub, hidx]

private theorem holWordReverse_or {width : Nat} [NeZero width]
    (w v : BitVec width) :
    holWordReverse (w ||| v) = holWordReverse w ||| holWordReverse v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordReverse, getLsbD_holFcpWord, BitVec.getLsbD_or, hi,
    decide_true, Bool.true_and]

private theorem holWordReverse_and {width : Nat} [NeZero width]
    (w v : BitVec width) :
    holWordReverse (w &&& v) = holWordReverse w &&& holWordReverse v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordReverse, getLsbD_holFcpWord, BitVec.getLsbD_and, hi,
    decide_true, Bool.true_and]

private theorem holWordReverse_xor {width : Nat} [NeZero width]
    (w v : BitVec width) :
    holWordReverse (w ^^^ v) = holWordReverse w ^^^ holWordReverse v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordReverse, getLsbD_holFcpWord, BitVec.getLsbD_xor, hi,
    decide_true, Bool.true_and]

private theorem holWordReverse_not {width : Nat} [NeZero width]
    (w : BitVec width) :
    holWordReverse (~~~w) = ~~~(holWordReverse w) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hiw : width - 1 - i < width := by omega
  simp only [holWordReverse, getLsbD_holFcpWord, BitVec.getLsbD_not, hi,
    hiw, decide_true, Bool.true_and]

private theorem holWordReverse_eq_zero {width : Nat} [NeZero width]
    (w : BitVec width) :
    holWordReverse w = (0 : BitVec width) ↔ w = 0 := by
  constructor
  · intro h
    have h2 := congrArg holWordReverse h
    rw [holWordReverse_reverse, holWordReverse_zero] at h2
    exact h2
  · intro h
    subst h
    exact holWordReverse_zero

private theorem holWordReverse_eq_negOne {width : Nat} [NeZero width]
    (w : BitVec width) :
    holWordReverse w = -(1 : BitVec width) ↔ w = -(1 : BitVec width) := by
  constructor
  · intro h
    have h2 := congrArg holWordReverse h
    rw [holWordReverse_reverse, holWordReverse_wordT] at h2
    exact h2
  · intro h
    subst h
    exact holWordReverse_wordT

/-- Original `word_reverse_thm` (`wordsScript.sml:5699`): the word-reversal
    congruence laws and zero/all-ones tests. -/
-- Proof length: HOL 7 lines; Lean 12 proof lines + 81 helper lines (about 13.3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "word_reverse_thm" 5699
  (words_as_type_indexed_bitvec)]
theorem holWordReverse_thm {width : Nat} [NeZero width]
    (w v : BitVec width) (n : Nat) :
    (holWordReverse (holWordReverse w) = w) ∧
    (holWordReverse (w <<< n) = (holWordReverse w) >>> n) ∧
    (holWordReverse (w >>> n) = (holWordReverse w) <<< n) ∧
    (holWordReverse (w ||| v) = holWordReverse w ||| holWordReverse v) ∧
    (holWordReverse (w &&& v) = holWordReverse w &&& holWordReverse v) ∧
    (holWordReverse (w ^^^ v) = holWordReverse w ^^^ holWordReverse v) ∧
    (holWordReverse (~~~w) = ~~~(holWordReverse w)) ∧
    (holWordReverse (0 : BitVec width) = 0) ∧
    (holWordReverse (-(1 : BitVec width)) = -(1 : BitVec width)) ∧
    ((holWordReverse w = 0) ↔ (w = 0)) ∧
    ((holWordReverse w = -(1 : BitVec width)) ↔
      (w = -(1 : BitVec width))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact holWordReverse_reverse w
  · exact holWordReverse_lsl w n
  · exact holWordReverse_lsr w n
  · exact holWordReverse_or w v
  · exact holWordReverse_and w v
  · exact holWordReverse_xor w v
  · exact holWordReverse_not w
  · exact holWordReverse_zero
  · exact holWordReverse_wordT
  · exact holWordReverse_eq_zero w
  · exact holWordReverse_eq_negOne w

private theorem holWordMsb_signExtend_of_le {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (h : inWidth ≤ outWidth)
    (w : BitVec inWidth) :
    holWordMsb (w.signExtend outWidth) = holWordMsb w := by
  unfold holWordMsb
  rw [BitVec.getLsbD_signExtend]
  by_cases hlt : inWidth < outWidth
  · have hposOut : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
    have hle : outWidth - 1 < outWidth := by omega
    have hnot : ¬ outWidth - 1 < inWidth := by omega
    simp only [hle, decide_true, Bool.true_and, hnot, ite_false]
    rw [← BitVec.msb_eq_getLsbD_last]
  · have heq : inWidth = outWidth := by omega
    subst heq
    have hpos : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
    have hlt' : inWidth - 1 < inWidth := by omega
    simp [hlt']

/-- Original `sw2sw_sw2sw` (`wordsScript.sml:1645`):
    `sw2sw (sw2sw w) = if dimindex (:β) < dimindex (:α) ∧ dimindex (:β) <
      dimindex (:γ) then sw2sw (w2w w : β word) else sw2sw w`. -/
-- Proof length: HOL 4 lines; Lean 52 proof lines + 17 helper lines (about 17.3x).
@[hol "HOL/src/n-bit/wordsScript.sml" "sw2sw_sw2sw" 1645
  (words_as_type_indexed_bitvec)]
theorem holSw2sw_sw2sw {widthA : Nat} {widthB : Nat} {widthC : Nat}
    [NeZero widthA] [NeZero widthB] [NeZero widthC] (w : BitVec widthA) :
    ((w.signExtend widthB).signExtend widthC : BitVec widthC) =
      if widthB < widthA ∧ widthB < widthC then
        (w.setWidth widthB).signExtend widthC
      else w.signExtend widthC := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases H : widthB < widthA ∧ widthB < widthC
  · rw [ite_eq_left H]
    obtain ⟨hba, hbc⟩ := H
    have hmsb :
        holWordMsb (w.signExtend widthB) =
          holWordMsb (w.setWidth widthB) := by
      unfold holWordMsb
      rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
      have hposB : 0 < widthB := Nat.pos_of_ne_zero (NeZero.ne widthB)
      have hltB : widthB - 1 < widthB := by omega
      have hltA : widthB - 1 < widthA := by omega
      simp [hltB, hltA]
    rw [holSw2sw (inWidth := widthB) (outWidth := widthC)
        (w.signExtend widthB) i hi,
      holSw2sw (inWidth := widthB) (outWidth := widthC)
        (w.setWidth widthB) i hi]
    by_cases hib : i < widthB
    · have hcond : i < widthB ∨ widthC < widthB := Or.inl hib
      rw [ite_eq_left hcond, ite_eq_left hcond]
      rw [BitVec.getLsbD_signExtend, BitVec.getLsbD_setWidth]
      have hibA : i < widthA := by omega
      simp [hib, hibA]
    · have hcond : ¬ (i < widthB ∨ widthC < widthB) := by omega
      rw [ite_eq_right hcond, ite_eq_right hcond, hmsb]
  · rw [ite_eq_right H]
    by_cases hcb : widthC ≤ widthB
    · rw [BitVec.signExtend_eq_setWidth_of_le _ hcb]
      rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend,
        BitVec.getLsbD_signExtend]
      have hib : i < widthB := by omega
      simp [hi, hib]
    · have hbc : widthB < widthC := by omega
      have hba : widthA ≤ widthB := by
        have hnot : ¬ widthB < widthA := fun hlt => H ⟨hlt, hbc⟩
        omega
      rw [holSw2sw (inWidth := widthB) (outWidth := widthC)
          (w.signExtend widthB) i hi,
        holSw2sw (inWidth := widthA) (outWidth := widthC) w i hi]
      by_cases hia : i < widthA
      · have hib : i < widthB := by omega
        rw [ite_eq_left (Or.inl hib), ite_eq_left (Or.inl hia)]
        rw [BitVec.getLsbD_signExtend]
        simp [hib, hia]
      · rw [ite_eq_right (show ¬ (i < widthA ∨ widthC < widthA) by omega)]
        by_cases hib : i < widthB
        · rw [ite_eq_left (Or.inl hib)]
          rw [BitVec.getLsbD_signExtend]
          simp [hib, hia, holWordMsb_eq_bitvecMsb]
        · have hnotB : ¬ (i < widthB ∨ widthC < widthB) := by omega
          rw [ite_eq_right hnotB, holWordMsb_signExtend_of_le hba w]

/-- Original `w2n_add` (`wordsScript.sml:5266`):
    `¬word_msb a ∧ ¬word_msb b ⇒ w2n (a + b) = w2n a + w2n b`. -/
-- Proof length: HOL 5 lines; Lean 13 proof lines + 4 helper lines (about 3.4x).
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_add" 5266
  (words_as_type_indexed_bitvec)]
theorem holW2n_add {width : Nat} [NeZero width] (a b : BitVec width)
    (h : holWordMsb a = false ∧ holWordMsb b = false) :
    (a + b).toNat = a.toNat + b.toNat := by
  obtain ⟨ha, hb⟩ := h
  rw [holWordMsb_eq_bitvecMsb] at ha hb
  have haLt := BitVec.toNat_lt_of_msb_false ha
  have hbLt := BitVec.toNat_lt_of_msb_false hb
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hpow1 : 2 ^ width = 2 ^ (width - 1) * 2 := by
    have hw : (width - 1) + 1 = width := by omega
    calc
      2 ^ width = 2 ^ ((width - 1) + 1) := by rw [hw]
      _ = 2 ^ (width - 1) * 2 := by rw [Nat.pow_succ]
  have hpow : 2 ^ (width - 1) + 2 ^ (width - 1) = 2 ^ width := by
    rw [hpow1, Nat.mul_two]
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-- Original `w2n_add_2` (`wordsScript.sml:5276`):
    `w2n a + w2n b < dimword ⇒ w2n (a + b) = w2n a + w2n b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_add_2" 5276
  (words_as_type_indexed_bitvec)]
theorem holW2n_add_2 {width : Nat} [NeZero width]
    (a b : BitVec width) (h : a.toNat + b.toNat < 2 ^ width) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- Original `w2w_eq_n2w` (`wordsScript.sml:5482`):
    `dimindex (:α) ≤ dimindex (:β) ∧ y < dimword (:α) ⇒
      ((w2w x = n2w y : β word) ⇔ x = n2w y : α word)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_eq_n2w" 5482
  (words_as_type_indexed_bitvec)]
theorem holW2w_eq_n2w {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB] (x : BitVec widthA) (y : Nat)
    (h : widthA ≤ widthB ∧ y < 2 ^ widthA) :
    ((x.setWidth widthB : BitVec widthB) =
        (BitVec.ofNat widthB y : BitVec widthB)) ↔
      x = (BitVec.ofNat widthA y : BitVec widthA) := by
  obtain ⟨hle, hy⟩ := h
  have hyB : y < 2 ^ widthB :=
    Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) hle)
  constructor
  · intro hEq
    apply BitVec.eq_of_toNat_eq
    have hnat := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_setWidth_of_le hle, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hyB] at hnat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
    exact hnat
  · intro hEq
    rw [hEq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth_of_le hle, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hyB]

/-- Original `word_extract_eq_n2w` (`wordsScript.sml:5497`):
    `dimindex (:α) ≤ dimindex (:β) ∧ dimindex (:α) - 1 ≤ h ∧
      y < dimword (:α) ⇒ (((h >< 0) x = n2w y : β word) ⇔ x = n2w y)`. -/
-- Proof length: HOL 4 lines; Lean 15 proof lines (about 3.75x).
@[hol "HOL/src/n-bit/wordsScript.sml" "word_extract_eq_n2w" 5497
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_eq_n2w {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB] (x : BitVec widthA) (h : Nat)
    (y : Nat) (hh : widthA ≤ widthB ∧ widthA - 1 ≤ h ∧ y < 2 ^ widthA) :
    ((holWordExtractWidth (inWidth := widthA) (outWidth := widthB) h 0 x) =
        (BitVec.ofNat widthB y : BitVec widthB)) ↔
      x = (BitVec.ofNat widthA y : BitVec widthA) := by
  obtain ⟨hle, hbound, hy⟩ := hh
  have hext :
      holWordExtractWidth (inWidth := widthA) (outWidth := widthB) h 0 x =
        (x.setWidth widthB : BitVec widthB) := by
    by_cases hEq : h = widthA - 1
    · subst hEq
      exact (holSetWidth_extract x).symm
    · have hA : widthA ≤ h := by omega
      have hmin :=
        (holWordExtract_min_high (inWidth := widthA)
          (outWidth := widthB)).1 h 0 x ⟨by omega, hA⟩
      rw [hmin]
      exact (holSetWidth_extract x).symm
  rw [hext]
  exact holW2w_eq_n2w x y ⟨hle, hy⟩

private theorem bitVec_toNat_one_eq {width : Nat} [NeZero width] :
    (1 : BitVec width).toNat = 1 := by
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  simpa using BitVec.toNat_one hpos

/-- Original `SUC_WORD_PRED` (`wordsScript.sml:5795`):
    `x ≠ 0w ⇒ SUC (w2n (x - 1w)) = w2n x`. -/
-- Proof length: HOL 6 lines; Lean 13 proof lines + 2 helper lines (about 2.5x).
@[hol "HOL/src/n-bit/wordsScript.sml" "SUC_WORD_PRED" 5795
  (words_as_type_indexed_bitvec)]
theorem holSuc_word_pred {width : Nat} [NeZero width] (x : BitVec width)
    (h : x ≠ 0) : (x - (1 : BitVec width)).toNat + 1 = x.toNat := by
  have hxpos : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h0 | hp
    · exfalso
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa using h0
    · exact hp
  have h1 : (1 : BitVec width).toNat = 1 := bitVec_toNat_one_eq
  have hle : (1 : BitVec width) ≤ x := by
    rw [BitVec.le_def, h1]
    exact hxpos
  rw [BitVec.toNat_sub_of_le hle, h1]
  omega

/-- Original `WORD_PRED_THM` (`wordsScript.sml:5806`):
    `m ≠ 0w ⇒ w2n (m - 1w) < w2n m`. -/
-- Proof length: HOL 1 line; Lean 13 proof lines + 2 helper lines (about 15x).
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_PRED_THM" 5806
  (words_as_type_indexed_bitvec)]
theorem holWord_pred_thm {width : Nat} [NeZero width] (m : BitVec width)
    (h : m ≠ 0) : (m - (1 : BitVec width)).toNat < m.toNat := by
  have hmpos : 0 < m.toNat := by
    rcases Nat.eq_zero_or_pos m.toNat with h0 | hp
    · exfalso
      apply h
      apply BitVec.eq_of_toNat_eq
      simpa using h0
    · exact hp
  have h1 : (1 : BitVec width).toNat = 1 := bitVec_toNat_one_eq
  have hle : (1 : BitVec width) ≤ m := by
    rw [BitVec.le_def, h1]
    exact hmpos
  rw [BitVec.toNat_sub_of_le hle, h1]
  omega

/-- Original `LSR_LESS` (`wordsScript.sml:5824`):
    `y ≠ 0w ∧ 0 < m ⇒ w2n (y >>> m) < w2n y`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "LSR_LESS" 5824
  (words_as_type_indexed_bitvec)]
theorem holLsr_less {width : Nat} [NeZero width] (m : Nat)
    (y : BitVec width) (h : y ≠ 0 ∧ 0 < m) :
    (y >>> m).toNat < y.toNat := by
  obtain ⟨hy, hm⟩ := h
  have hyn : y.toNat ≠ 0 := by
    intro h0
    apply hy
    apply BitVec.eq_of_toNat_eq
    simpa using h0
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  exact Nat.div_lt_self (Nat.pos_of_ne_zero hyn)
    (Nat.one_lt_two_pow (by omega))

/-- Original `w2n_w2w` (`wordsScript.sml:1821`):
    `w2n (w2w w : β word) = if dimindex (:α) ≤ dimindex (:β) then w2n w
      else w2n ((dimindex (:β) - 1 -- 0) w)`.
    Proof length: HOL 7 lines; Lean 15 proof lines (about 2.1x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_w2w" 1821
  (words_as_type_indexed_bitvec)]
theorem holW2n_setWidth {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB]
    (w : BitVec widthA) :
    (w.setWidth widthB).toNat =
      if widthA ≤ widthB then w.toNat
      else (holWordBits (widthB - 1) 0 w).toNat := by
  rw [BitVec.toNat_setWidth]
  by_cases hle : widthA ≤ widthB
  · rw [ite_eq_left hle]
    exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le w.isLt
      (Nat.pow_le_pow_right (by decide) hle))
  · rw [ite_eq_right hle]
    have hlt : widthB < widthA := Nat.lt_of_not_le hle
    have hposB : 0 < widthB := Nat.pos_of_ne_zero (NeZero.ne widthB)
    have hltB : (holWordBits (widthB - 1) 0 w).toNat < 2 ^ widthB := by
      have h := holWordBits_toNat_lt (widthB - 1) 0 w
      have h' : (widthB - 1).succ - 0 = widthB := by omega
      rw [h'] at h
      exact h
    rw [← Nat.mod_eq_of_lt hltB]
    exact (holWordBits_zero_toNat_mod widthB hposB hlt w).symm

/-- Original `w2n_11_lift` (`wordsScript.sml:1874`):
    `dimindex (:α) ≤ dimindex (:γ) ∧ dimindex (:β) ≤ dimindex (:γ) ⇒
      ((w2n a = w2n b) ⇔ (w2w a : γ word) = (w2w b : γ word))`.
    Proof length: HOL 3 lines; Lean 15 proof lines (about 5x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_11_lift" 1874
  (words_as_type_indexed_bitvec)]
theorem holW2n_11_lift {widthA : Nat} {widthB : Nat} {widthC : Nat}
    [NeZero widthA] [NeZero widthB] [NeZero widthC]
    (a : BitVec widthA) (b : BitVec widthB)
    (h : widthA ≤ widthC ∧ widthB ≤ widthC) :
    (a.toNat = b.toNat) ↔
      ((a.setWidth widthC : BitVec widthC) =
        (b.setWidth widthC : BitVec widthC)) := by
  obtain ⟨hleA, hleB⟩ := h
  have ha : a.toNat < 2 ^ widthC := Nat.lt_of_lt_of_le a.isLt
    (Nat.pow_le_pow_right (by decide) hleA)
  have hb : b.toNat < 2 ^ widthC := Nat.lt_of_lt_of_le b.isLt
    (Nat.pow_le_pow_right (by decide) hleB)
  constructor
  · intro hEq
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, hEq]
  · intro hEq
    have hnat := congrArg BitVec.toNat hEq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
    exact hnat

/-- Original `word_extract_w2w` (`wordsScript.sml:1899`):
    `dimindex (:α) ≤ dimindex (:β) ⇒
      ((h >< l) (w2w w : β word) : γ word) = ((h >< l) w : γ word)`.
    Proof length: HOL 6 lines; Lean 20 proof lines (about 3.3x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_extract_w2w" 1899
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_setWidth {widthA : Nat} {widthB : Nat} {widthC : Nat}
    [NeZero widthA] [NeZero widthB] [NeZero widthC]
    (w : BitVec widthA) (h l : Nat) (hle : widthA ≤ widthB) :
    holWordExtractWidth (inWidth := widthB) (outWidth := widthC) h l
        (w.setWidth widthB) =
      holWordExtractWidth (inWidth := widthA) (outWidth := widthC) h l w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordExtractWidth, holWordBits, getLsbD_holFcpWord,
    BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hil : i + l < widthA
  · have hposA : 0 < widthA := Nat.pos_of_ne_zero (NeZero.ne widthA)
    have hiA : i < widthA := by omega
    have hiB : i < widthB := Nat.lt_of_lt_of_le hiA hle
    have hilB : i + l < widthB := Nat.lt_of_lt_of_le hil hle
    have hminA : (i + l ≤ min h (widthA - 1)) ↔ i + l ≤ h := by omega
    have hminB : (i + l ≤ min h (widthB - 1)) ↔ i + l ≤ h := by omega
    simp [hiA, hiB, hilB, hminA, hminB]
  · have hposA : 0 < widthA := Nat.pos_of_ne_zero (NeZero.ne widthA)
    have hge : widthA ≤ i + l := Nat.le_of_not_lt hil
    have hfalse : w.getLsbD (i + l) = false :=
      BitVec.getLsbD_of_ge w (i + l) hge
    have hcondA : ¬ (i + l ≤ min h (widthA - 1)) := by
      have := Nat.min_le_right h (widthA - 1)
      omega
    simp [hfalse, hcondA]

/-- Original `w2n_lsr` (`wordsScript.sml:3790`):
    `w2n (w >>> m) = w2n w DIV (2 ** m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2n_lsr" 3790
  (words_as_type_indexed_bitvec)]
theorem holW2n_lsr {width : Nat} [NeZero width] (w : BitVec width) (m : Nat) :
    (w >>> m).toNat = w.toNat / 2 ^ m := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- Original `WORD_DIV_LSR` (`wordsScript.sml:3816`):
    `n < dimindex (:α) ⇒ m >>> n = m // (n2w (2 ** n))`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_DIV_LSR" 3816
  (words_as_type_indexed_bitvec)]
theorem holWordDiv_lsr {width : Nat} [NeZero width] (m : BitVec width) (n : Nat)
    (hn : n < width) :
    m >>> n = m / (BitVec.ofNat width (2 ^ n) : BitVec width) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_udiv,
    BitVec.toNat_ofNat]
  have hlt : 2 ^ n < 2 ^ width := Nat.pow_lt_pow_right (by decide) hn
  rw [Nat.mod_eq_of_lt hlt]

/-- Original `WORD_MOD_1` (`wordsScript.sml:3830`): `word_mod m 1w = 0w`.
    Proof length: HOL 1 line; Lean 5 proof lines (about 5x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MOD_1" 3830
  (words_as_type_indexed_bitvec)]
theorem holWordMod_one {width : Nat} [NeZero width] (m : BitVec width) :
    m % (1 : BitVec width) = 0 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, bitVec_toNat_one_eq]
  have h0 : (0 : BitVec width).toNat = 0 := rfl
  rw [h0]
  exact Nat.mod_one _

/-- Original `WORD_MOD_POW2` (`wordsScript.sml:3836`):
    `v < dimindex (:α) - 1 ⇒ word_mod m (n2w (2 ** SUC v)) = (v -- 0) m`.
    Proof length: HOL 5 lines; Lean 17 proof lines (about 3.4x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_MOD_POW2" 3836
  (words_as_type_indexed_bitvec)]
theorem holWordMod_pow2 {width : Nat} [NeZero width] (m : BitVec width)
    (v : Nat) (hv : v < width - 1) :
    m % (BitVec.ofNat width (2 ^ Nat.succ v) : BitVec width) =
      holWordBits v 0 m := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_ofNat]
  have hposW : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have hvlt : Nat.succ v < width := by omega
  have hpowlt : 2 ^ Nat.succ v < 2 ^ width :=
    Nat.pow_lt_pow_right (by decide) hvlt
  rw [Nat.mod_eq_of_lt hpowlt]
  have hbitsmod := holWordBits_zero_toNat_mod (width := width)
    (Nat.succ v) (by omega) hvlt m
  have hvsucc : Nat.succ v - 1 = v := by omega
  rw [hvsucc] at hbitsmod
  have hbitslt : (holWordBits v 0 m).toNat < 2 ^ Nat.succ v := by
    have h := holWordBits_toNat_lt (width := width) v 0 m
    rw [Nat.sub_zero] at h
    exact h
  rw [Nat.mod_eq_of_lt hbitslt] at hbitsmod
  exact hbitsmod.symm

/-- Original `w2w_LSL` (`wordsScript.sml:3895`):
    `w2w (w << n) : β word = if n < dimindex (:α) then
      (w2w ((dimindex (:α) - 1 - n -- 0) w) : β word) << n else 0w`.
    Proof length: HOL 8 lines; Lean 25 proof lines (about 3.1x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_LSL" 3895
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_shiftLeft {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB] (w : BitVec widthA) (n : Nat) :
    (w <<< n).setWidth widthB =
      if n < widthA then
        (holWordBits (widthA - 1 - n) 0 w).setWidth widthB <<< n
      else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hn : n < widthA
  · rw [ite_eq_left hn]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft, holWordBits, getLsbD_holFcpWord, Nat.add_zero]
    have hposA : 0 < widthA := Nat.pos_of_ne_zero (NeZero.ne widthA)
    by_cases hni : i < n
    · simp [hni]
    · have hge : n ≤ i := Nat.le_of_not_lt hni
      have hsubB : i - n < widthB := by omega
      by_cases hltA : i < widthA
      · have h1 : i - n < widthA := by omega
        have h2 : i - n ≤ widthA - 1 - n := by omega
        simp [hni, hltA, h1, h2, hsubB]
      · have hnot2 : ¬ (i - n ≤ widthA - 1 - n) := by omega
        simp [hni, hltA, hnot2, hsubB]
  · rw [ite_eq_right hn]
    simp only [BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
      BitVec.getLsbD_shiftLeft]
    have hge : widthA ≤ n := Nat.le_of_not_lt hn
    by_cases hiA : i < widthA
    · have hin : i < n := by omega
      simp [hiA, hin, hi]
    · simp [hiA, hi]

/-- Original `n2w_DIV` (`wordsScript.sml:3913`):
    `a < dimword (:α) ⇒ n2w (a DIV (2 ** n)) = n2w a >>> n`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_DIV" 3913
  (words_as_type_indexed_bitvec)]
theorem holOfNat_div {width : Nat} [NeZero width] (a n : Nat)
    (ha : a < 2 ^ width) :
    (BitVec.ofNat width (a / 2 ^ n) : BitVec width) =
      (BitVec.ofNat width a : BitVec width) >>> n := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha]
  have hquot : a / 2 ^ n < 2 ^ width :=
    Nat.lt_of_le_of_lt (Nat.div_le_self a (2 ^ n)) ha
  rw [Nat.mod_eq_of_lt hquot]

/-- Original `WORD_BITS_LSL` (`wordsScript.sml:3929`):
    `h < dimindex (:α) ⇒
      ((h -- l) (w << n) = if n ≤ h then
        (h - n -- l - n) w << (n - l) else 0w)`.
    Proof length: HOL 14 lines; Lean 34 proof lines (about 2.4x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_BITS_LSL" 3929
  (words_as_type_indexed_bitvec)]
theorem holWordBits_shiftLeft {width : Nat} [NeZero width] (h l n : Nat)
    (w : BitVec width) (hh : h < width) :
    holWordBits h l (w <<< n) =
      if n ≤ h then holWordBits (h - n) (l - n) w <<< (n - l) else 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases hle : n ≤ h
  · rw [ite_eq_left hle]
    have hhle : h ≤ width - 1 := by omega
    have hminL : min h (width - 1) = h := Nat.min_eq_left hhle
    have hminR : min (h - n) (width - 1) = h - n := by
      apply Nat.min_eq_left
      omega
    simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_shiftLeft,
      hi, decide_true, Bool.true_and, hminL, hminR]
    by_cases hni : i + l < n
    · have hnlt : i < n - l := by omega
      simp [hni, hnlt]
    · have hge : n ≤ i + l := Nat.le_of_not_lt hni
      have hnlt : ¬ i < n - l := by omega
      by_cases hleH : i + l ≤ h
      · have hsubidx : i - (n - l) + (l - n) = i + l - n := by omega
        have hltw : i + l < width := by omega
        have hjw : i - (n - l) < width := by omega
        rw [hsubidx]
        have hcondR : i + l - n ≤ h - n := by omega
        simp [hni, hleH, hltw, hjw, hcondR, hnlt]
      · have hcondR : ¬ (i - (n - l) + (l - n) ≤ h - n) := by omega
        simp [hni, hleH, hcondR, hnlt]
  · rw [ite_eq_right hle]
    simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_shiftLeft,
      hi, decide_true, Bool.true_and]
    by_cases hcond : i + l ≤ min h (width - 1)
    · have hin : i + l < n := by
        have := Nat.min_le_left h (width - 1)
        omega
      simp [hcond, hin]
    · simp [hcond]

private theorem setWidth_shiftLeft_of_toNat_mul_lt
    {widthA : Nat} {widthB : Nat} [NeZero widthA] [NeZero widthB]
    (x : BitVec widthA) (n : Nat)
    (hno : x.toNat * 2 ^ n < 2 ^ widthA) :
    (x <<< n).setWidth widthB = (x.setWidth widthB) <<< n := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hno]
  exact (Nat.mod_mul_mod x.toNat (2 ^ n) (2 ^ widthB)).symm

/-- Original `WORD_EXTRACT_LSL` (`wordsScript.sml:3953`):
    `h < dimindex (:α) ⇒
      ((h >< l) (w << n) = if n ≤ h then
        (h - n >< l - n) w << (n - l) else 0w)`.
    Proof length: HOL 7 lines; Lean 15 proof lines (about 2.1x), plus the
    4-line private setWidth_shiftLeft_of_toNat_mul_lt helper (about 2.7x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_LSL" 3953
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_shiftLeft {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB] (h l n : Nat) (w : BitVec widthA)
    (hh : h < widthA) :
    holWordExtractWidth (inWidth := widthA) (outWidth := widthB) h l
        (w <<< n) =
      if n ≤ h then
        holWordExtractWidth (inWidth := widthA) (outWidth := widthB)
            (h - n) (l - n) w <<< (n - l)
      else 0 := by
  unfold holWordExtractWidth
  by_cases hle : n ≤ h
  · rw [ite_eq_left hle]
    rw [holWordBits_shiftLeft h l n w hh, ite_eq_left hle]
    have hno : (holWordBits (h - n) (l - n) w).toNat * 2 ^ (n - l) <
        2 ^ widthA := by
      have hlt := holWordBits_toNat_lt (width := widthA) (h - n) (l - n) w
      have hexp : Nat.succ (h - n) - (l - n) + (n - l) ≤ widthA := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hlt (Nat.two_pow_pos (n - l))
      rw [← Nat.pow_add] at hmul
      exact Nat.lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by decide) hexp)
    rw [setWidth_shiftLeft_of_toNat_mul_lt _ (n - l) hno]
  · rw [ite_eq_right hle]
    rw [holWordBits_shiftLeft h l n w hh, ite_eq_right hle]
    exact BitVec.setWidth_zero widthB widthA

/-- Original `word_lsr_n2w` (`wordsScript.sml:3653`):
    `w >>> n = (dimindex (:α) - 1 -- n) w`.
    Proof length: HOL 2 lines; Lean 7 proof lines (about 3.5x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lsr_n2w" 3653
  (words_as_type_indexed_bitvec)]
theorem holWordLsr_eq_wordBits {width : Nat} [NeZero width]
    (w : BitVec width) (n : Nat) :
    w >>> n = holWordBits (width - 1) n w := by
  have hw : holWordBits (width - 1) 0 w = w :=
    holWordBits_all w (width - 1) (Nat.le_refl _)
  calc
    w >>> n = (holWordBits (width - 1) 0 w) >>> n := by rw [hw]
    _ = holWordBits (width - 1) (0 + n) w :=
      holWordBits_lsr (width - 1) 0 w n
    _ = holWordBits (width - 1) n w := by rw [Nat.zero_add]

/-- Original `word_lsl_n2w` (`wordsScript.sml:3629`):
    `(n2w m) << n = if dimindex (:α) - 1 < n then 0w
      else n2w (m * 2 ** n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_lsl_n2w" 3629
  (words_as_type_indexed_bitvec)]
theorem holOfNat_shiftLeft {width : Nat} [NeZero width] (n m : Nat) :
    (BitVec.ofNat width m : BitVec width) <<< n =
      if width - 1 < n then 0
      else (BitVec.ofNat width (m * 2 ^ n) : BitVec width) := by
  apply BitVec.eq_of_toNat_eq
  by_cases hgt : width - 1 < n
  · rw [ite_eq_left hgt]
    have hwn : width ≤ n := by
      have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
      omega
    rw [BitVec.shiftLeft_eq_zero hwn]
    rfl
  · rw [ite_eq_right hgt]
    simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
    exact Nat.mod_mul_mod m (2 ^ n) (2 ^ width)

/-- Original `word_div_1` (`wordsScript.sml:5438`):
    `v // 1w = v`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_div_1" 5438
  (words_as_type_indexed_bitvec)]
theorem holWordDiv_one {width : Nat} [NeZero width] (v : BitVec width) :
    v / (1 : BitVec width) = v := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, bitVec_toNat_one_eq, Nat.div_one]

end Flapjack

