module

public import Flapjack.Misc.Alignment
public import Flapjack.Misc.TestBit

@[expose] public section

/-! Counterpart of the pinned `HOL/src/n-bit/wordsScript.sml` bitwise `n2w`
    and unsigned-order theorem group. -/

namespace Flapjack

private theorem holNumBitwise_lt_two_pow (n : Nat) (op : Bool → Bool → Bool)
    (x y : Nat) : holNumBitwise n op x y < 2 ^ n := by
  induction n with
  | zero => simp [holNumBitwise]
  | succ k ih =>
    have hunfold : holNumBitwise (k + 1) op x y =
        holNumBitwise k op x y +
          holSbit (op (holBit k x) (holBit k y)) k := rfl
    rw [hunfold]
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by
      rw [Nat.pow_succ]
      omega
    rw [hpow]
    cases hb : op (holBit k x) (holBit k y) with
    | true =>
      rw [holSbit]
      simp
      exact ih
    | false =>
      rw [holSbit]
      simp
      exact Nat.lt_of_lt_of_le ih (Nat.le_add_left (2 ^ k) (2 ^ k))

private theorem holNumBitwise_testBit (n : Nat) (op : Bool → Bool → Bool)
    (x y i : Nat) (hi : i < n) :
    (holNumBitwise n op x y).testBit i = op (holBit i x) (holBit i y) := by
  induction n generalizing i with
  | zero => omega
  | succ k ih =>
    have hunfold : holNumBitwise (k + 1) op x y =
        holNumBitwise k op x y +
          holSbit (op (holBit k x) (holBit k y)) k := rfl
    have hsbit : holSbit (op (holBit k x) (holBit k y)) k =
        2 ^ k * (if op (holBit k x) (holBit k y) then 1 else 0) := by
      unfold holSbit
      cases op (holBit k x) (holBit k y)
      all_goals simp
    rw [hunfold, hsbit, Nat.add_comm]
    have hlt := holNumBitwise_lt_two_pow k op x y
    rw [Nat.testBit_two_pow_mul_add
      (a := (if op (holBit k x) (holBit k y) then 1 else 0))
      (b := holNumBitwise k op x y) (i := k) hlt i]
    by_cases hik : i < k
    · rw [if_pos hik]
      exact ih i hik
    · rw [if_neg hik]
      have hik' : i = k := by omega
      subst i
      cases hb : op (holBit k x) (holBit k y) with
      | true => simp
      | false => simp

/-- Original `word_and_n2w` (`wordsScript.sml:1121`):
    `(n2w n):'a word && (n2w m) = n2w (BITWISE ^WL (/\) n m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_and_n2w" 1121
  (words_as_type_indexed_bitvec)]
theorem holN2w_and {width : Nat} [NeZero width] (n m : Nat) :
    (BitVec.ofNat width n : BitVec width) &&&
        (BitVec.ofNat width m : BitVec width) =
      (BitVec.ofNat width
        (holNumBitwise width (fun x y => x && y) n m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat]
  rw [holNumBitwise_testBit width (fun x y => x && y) n m i hi]
  simp [holBit, hi]

/-- Original `word_or_n2w` (`wordsScript.sml:1127`):
    `(n2w n):'a word || (n2w m) = n2w (BITWISE ^WL (\/) n m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_or_n2w" 1127
  (words_as_type_indexed_bitvec)]
theorem holN2w_or {width : Nat} [NeZero width] (n m : Nat) :
    (BitVec.ofNat width n : BitVec width) |||
        (BitVec.ofNat width m : BitVec width) =
      (BitVec.ofNat width
        (holNumBitwise width (fun x y => x || y) n m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat]
  rw [holNumBitwise_testBit width (fun x y => x || y) n m i hi]
  simp [holBit, hi]

/-- Original `word_xor_n2w` (`wordsScript.sml:1133`):
    `(n2w n):'a word ?? (n2w m) =
      n2w (BITWISE ^WL (\x y. ~(x = y)) n m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_xor_n2w" 1133
  (words_as_type_indexed_bitvec)]
theorem holN2w_xor {width : Nat} [NeZero width] (n m : Nat) :
    (BitVec.ofNat width n : BitVec width) ^^^
        (BitVec.ofNat width m : BitVec width) =
      (BitVec.ofNat width
        (holNumBitwise width (fun x y => x != y) n m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat]
  rw [holNumBitwise_testBit width (fun x y => x != y) n m i hi]
  simp [holBit, hi]

/-- Original `word_nand_n2w` (`wordsScript.sml:1139`):
    `(n2w n):'a word ~&& (n2w m) =
      n2w (BITWISE ^WL (\x y. ~(x /\ y)) n m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_nand_n2w" 1139
  (words_as_type_indexed_bitvec)]
theorem holN2w_nand {width : Nat} [NeZero width] (n m : Nat) :
    holWordNand
        (BitVec.ofNat width n : BitVec width)
        (BitVec.ofNat width m : BitVec width) =
      (BitVec.ofNat width
        (holNumBitwise width (fun x y => !(x && y)) n m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordNand, getLsbD_holFcpWord, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  rw [holNumBitwise_testBit width (fun x y => !(x && y)) n m i hi]
  simp [holBit, hi]

/-- Original `word_nor_n2w` (`wordsScript.sml:1145`):
    `(n2w n):'a word ~|| (n2w m) =
      n2w (BITWISE ^WL (\x y. ~(x \/ y)) n m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_nor_n2w" 1145
  (words_as_type_indexed_bitvec)]
theorem holN2w_nor {width : Nat} [NeZero width] (n m : Nat) :
    holWordNor
        (BitVec.ofNat width n : BitVec width)
        (BitVec.ofNat width m : BitVec width) =
      (BitVec.ofNat width
        (holNumBitwise width (fun x y => !(x || y)) n m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordNor, getLsbD_holFcpWord, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  rw [holNumBitwise_testBit width (fun x y => !(x || y)) n m i hi]
  simp [holBit, hi]

/-- Original `word_xnor_n2w` (`wordsScript.sml:1151`):
    `(n2w n):'a word ~?? (n2w m) =
      n2w (BITWISE ^WL (=) n m)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_xnor_n2w" 1151
  (words_as_type_indexed_bitvec)]
theorem holN2w_xnor {width : Nat} [NeZero width] (n m : Nat) :
    holWordXnor
        (BitVec.ofNat width n : BitVec width)
        (BitVec.ofNat width m : BitVec width) =
      (BitVec.ofNat width
        (holNumBitwise width (fun x y => x == y) n m) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordXnor, getLsbD_holFcpWord, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
  rw [holNumBitwise_testBit width (fun x y => x == y) n m i hi]
  simp [holBit, hi]
  cases n.testBit i
  all_goals cases m.testBit i
  all_goals simp

/-- Original `WORD_LO` (`wordsScript.sml:4570`):
    `a <+ b <=> w2n a < w2n b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LO" 4570
  (words_as_type_indexed_bitvec)]
theorem holWordLo_iff {width : Nat} [NeZero width] (a b : BitVec width) :
    (a < b) ↔ a.toNat < b.toNat := by
  rw [BitVec.lt_def]

/-- Original `WORD_LS` (`wordsScript.sml:4600`):
    `a <=+ b <=> w2n a <= w2n b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LS" 4600
  (words_as_type_indexed_bitvec)]
theorem holWordLs_iff {width : Nat} [NeZero width] (a b : BitVec width) :
    (a ≤ b) ↔ a.toNat ≤ b.toNat := by
  rw [BitVec.le_def]

/-- Original `WORD_HI` (`wordsScript.sml:4605`):
    `a >+ b <=> w2n a > w2n b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_HI" 4605
  (words_as_type_indexed_bitvec)]
theorem holWordHi_iff {width : Nat} [NeZero width] (a b : BitVec width) :
    (a > b) ↔ a.toNat > b.toNat := by
  simp [BitVec.lt_def]

/-- Original `WORD_HS` (`wordsScript.sml:4609`):
    `a >=+ b <=> w2n a >= w2n b`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_HS" 4609
  (words_as_type_indexed_bitvec)]
theorem holWordHs_iff {width : Nat} [NeZero width] (a b : BitVec width) :
    (a ≥ b) ↔ a.toNat ≥ b.toNat := by
  simp [BitVec.le_def]

private theorem holBits_testBit (h l n i : Nat) :
    (holBits h l n).testBit i =
      (decide (i + l ≤ h) && n.testBit (i + l)) := by
  rw [holBits, holMod2exp, holDiv2exp, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow]
  by_cases hle : i + l ≤ h
  · have hlt : i < h + 1 - l := by omega
    simp [hle, hlt]
  · have hlt : ¬ i < h + 1 - l := by omega
    simp [hle, hlt]

/-- Original `word_bits_n2w` (`wordsScript.sml:1681`):
    `(h -- l) (n2w n) = n2w (BITS (MIN h ^HB) l n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bits_n2w" 1681
  (words_as_type_indexed_bitvec)]
theorem holWordBits_n2w {width : Nat} [NeZero width] (h l n : Nat) :
    holWordBits h l (BitVec.ofNat width n : BitVec width) =
      (BitVec.ofNat width
        (holBits (min h (width - 1)) l n) : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_ofNat,
    BitVec.getLsbD_ofNat, holBits_testBit]
  have hpos : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  by_cases hc : i + l ≤ min h (width - 1)
  · have hlt : i + l < width := by omega
    simp [hi, hc, hlt]
  · simp [hi, hc]

/-- Original `n2w_BITS` (`wordsScript.sml:1890`):
    `h < dimindex ⇒ n2w (BITS h l n) = (h -- l) (n2w n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "n2w_BITS" 1890
  (words_as_type_indexed_bitvec)]
theorem holN2w_BITS {width : Nat} [NeZero width] (h l n : Nat)
    (hh : h < width) :
    (BitVec.ofNat width (holBits h l n) : BitVec width) =
      holWordBits h l (BitVec.ofNat width n : BitVec width) := by
  have hmin : min h (width - 1) = h := min_eq_left (by omega)
  rw [holWordBits_n2w h l n, hmin]

/-- Original `word_bits_w2w` (`wordsScript.sml:1789`):
    `(h -- l) (w2w w) = w2w ((MIN h (dimindex - 1) -- l) w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "word_bits_w2w" 1789
  (words_as_type_indexed_bitvec)]
theorem holWordBits_w2w {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth]
    (w : BitVec inWidth) (h l : Nat) :
    holWordBits h l (w.setWidth outWidth) =
      (holWordBits (min h (outWidth - 1)) l w).setWidth outWidth := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_setWidth]
  have hposO : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
  by_cases hiin : i < inWidth
  · simp only [hi, decide_true, hiin, Bool.true_and]
    by_cases hw : w.getLsbD (i + l) = true
    · have hbelt : i + l < inWidth := by
        by_contra hnot
        have hle : inWidth ≤ i + l := Nat.le_of_not_lt hnot
        have hf := BitVec.getLsbD_of_ge w (i + l) hle
        rw [hf] at hw
        contradiction
      have hbelt' : i + l ≤ inWidth - 1 := by omega
      have hCond : (i + l ≤ min h (outWidth - 1)) ↔
          (i + l ≤ min h (min (outWidth - 1) (inWidth - 1))) := by
        constructor
        · intro hc
          exact le_min (le_trans hc (min_le_left _ _))
            (le_min (le_trans hc (min_le_right _ _)) hbelt')
        · intro hR
          exact le_min (le_trans hR (min_le_left _ _))
            (le_trans (le_trans hR (min_le_right _ _)) (min_le_left _ _))
      by_cases hc : i + l ≤ min h (outWidth - 1)
      · have hlemin := le_trans hc (min_le_right h (outWidth - 1))
        have hltO : i + l < outWidth := by omega
        have hR := hCond.mp hc
        simp [hc, hltO, hR, hw]
      · have hR : ¬ i + l ≤ min h (min (outWidth - 1) (inWidth - 1)) :=
          fun hR => hc (hCond.mpr hR)
        simp [hc, hR]
    · have hwfalse : w.getLsbD (i + l) = false := by
        cases h : w.getLsbD (i + l) with
        | false => rfl
        | true => exact absurd h hw
      simp [hwfalse]
  · have hfalse : w.getLsbD (i + l) = false :=
      BitVec.getLsbD_of_ge w (i + l) (by omega)
    simp [hi, hiin, hfalse]

/-- Original `fcp_n2w` (`wordsScript.sml:1815`):
    `$FCP f = word_modify (\i b. f i) 0w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "fcp_n2w" 1815
  (words_as_type_indexed_bitvec)]
theorem holFcp_n2w {width : Nat} [NeZero width] (f : Nat → Bool) :
    (holFcpWord f : BitVec width) =
      holWordModify (fun i _ => f i) (0 : BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordModify_bit _ _ i hi, getLsbD_holFcpWord]
  simp [hi]

/-- Original `WORD_LO_word_0R` (`wordsScript.sml:5053`):
    `¬(n <+ 0w)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LO_word_0R" 5053
  (words_as_type_indexed_bitvec)]
theorem holWordLt_zero_right {width : Nat} [NeZero width]
    (n : BitVec width) : ¬ (n < (0 : BitVec width)) := by
  rw [BitVec.lt_def]
  change ¬ n.toNat < 0
  omega

/-- Original `WORD_LO_word_T_L` (`wordsScript.sml:5637`):
    `¬(-1w <+ n)`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LO_word_T_L" 5637
  (words_as_type_indexed_bitvec)]
theorem holWordLt_negOne_left {width : Nat} [NeZero width]
    (n : BitVec width) : ¬ (-(1 : BitVec width) < n) :=
  (holWordLt_negOne_iff.1 n)

/-- Original `WORD_LO_word_T_R` (`wordsScript.sml:5638`):
    `¬(n <+ -1w) ⇔ n = -1w`. -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_LO_word_T_R" 5638
  (words_as_type_indexed_bitvec)]
theorem holWordLt_negOne_right {width : Nat} [NeZero width]
    (n : BitVec width) :
    (¬ (n < -(1 : BitVec width))) ↔ n = -(1 : BitVec width) := by
  rw [holWordLt_negOne_iff.2 n]
  simp

end Flapjack
