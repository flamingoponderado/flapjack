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
    · rw [ite_eq_left hik]
      exact ih i hik
    · rw [ite_eq_right hik]
      have hik' : i = k := by omega
      subst i
      cases hb : op (holBit k x) (holBit k y) with
      | true => simp
      | false => simp

/-- Original `word_and_n2w` (`wordsScript.sml:1121`):
    `(n2w n):'a word && (n2w m) = n2w (BITWISE ^WL (/\) n m)`.
    Proof length: HOL 1 line; Lean 6 proof lines (about 6x), sharing the
    private holNumBitwise_lt_two_pow and holNumBitwise_testBit helpers. -/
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
    `(n2w n):'a word || (n2w m) = n2w (BITWISE ^WL (\/) n m)`.
    Proof length: HOL 1 line; Lean 6 proof lines (about 6x), sharing the
    private holNumBitwise_lt_two_pow and holNumBitwise_testBit helpers. -/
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
      n2w (BITWISE ^WL (\x y. ~(x = y)) n m)`.
    Proof length: HOL 1 line; Lean 6 proof lines (about 6x), sharing the
    private holNumBitwise_lt_two_pow and holNumBitwise_testBit helpers. -/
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
      n2w (BITWISE ^WL (\x y. ~(x /\ y)) n m)`.
    Proof length: HOL 1 line; Lean 6 proof lines (about 6x), sharing the
    private holNumBitwise_lt_two_pow and holNumBitwise_testBit helpers. -/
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
      n2w (BITWISE ^WL (\x y. ~(x \/ y)) n m)`.
    Proof length: HOL 1 line; Lean 6 proof lines (about 6x), sharing the
    private holNumBitwise_lt_two_pow and holNumBitwise_testBit helpers. -/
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
      n2w (BITWISE ^WL (=) n m)`.
    Proof length: HOL 1 line; Lean 9 proof lines (about 9x), sharing the
    private holNumBitwise_lt_two_pow and holNumBitwise_testBit helpers. -/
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
    `(h -- l) (n2w n) = n2w (BITS (MIN h ^HB) l n)`.
    Proof length: HOL 3 lines; Lean 9 proof lines plus the 7-line private
    holBits_testBit helper (about 5.3x). -/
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
    `(h -- l) (w2w w) = w2w ((MIN h (dimindex - 1) -- l) w)`.
    Proof length: HOL 6 lines; Lean 39 proof lines (about 6.5x). -/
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
    `$FCP f = word_modify (\i b. f i) 0w`.
    Proof length: HOL 1 line; Lean 4 proof lines (about 4x). -/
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
    `¬(n <+ 0w)`. Proof length: HOL 1 line; Lean 3 proof lines (about 3x). -/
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

private theorem getLsbD_eq_testBit {width : Nat} (a : BitVec width) (i : Nat) :
    a.getLsbD i = (decide (i < width) && a.toNat.testBit i) := by
  by_cases hi : i < width
  · rw [BitVec.getLsbD_eq_getElem hi, BitVec.getElem_eq_testBit_toNat]
    simp [hi]
  · have hge : width ≤ i := Nat.le_of_not_lt hi
    rw [BitVec.getLsbD_of_ge a i hge]
    have hlt : a.toNat < 2 ^ i :=
      Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hge)
    rw [Nat.testBit_eq_false_of_lt hlt]
    simp [hi]

private theorem testBit_toNat_of_ge {width : Nat} (a : BitVec width)
    {i : Nat} (hi : width ≤ i) : a.toNat.testBit i = false :=
  Nat.testBit_eq_false_of_lt
    (Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) hi))

private theorem holWordBits_zero_eq_ofNat {width : Nat} [NeZero width]
    (h : Nat) (w : BitVec width) :
    holWordBits h 0 w =
      (BitVec.ofNat width (w.toNat % 2 ^ (min h (width - 1) + 1)) :
        BitVec width) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [holWordBits, getLsbD_holFcpWord, BitVec.getLsbD_ofNat,
    Nat.testBit_mod_two_pow, getLsbD_eq_testBit]
  simp only [hi, decide_true, Bool.true_and, Nat.add_zero]
  have hiff : i ≤ min h (width - 1) ↔ i < min h (width - 1) + 1 := by omega
  by_cases hiw : i < width
  · simp [hiff]
  · simp [testBit_toNat_of_ge w (Nat.le_of_not_lt hiw)]

private theorem holSetWidth_ofNat_mod {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB] (n : Nat) :
    (BitVec.ofNat widthA n).setWidth widthB =
      if widthB ≤ widthA then (BitVec.ofNat widthB n : BitVec widthB)
      else (BitVec.ofNat widthB (n % 2 ^ widthA) : BitVec widthB) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth]
  by_cases hle : widthB ≤ widthA
  · rw [ite_eq_left hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle)]
  · rw [ite_eq_right hle, BitVec.toNat_ofNat, BitVec.toNat_ofNat]

/-- Original `w2w_n2w` (`wordsScript.sml:1858`):
    `w2w (n2w n : α word) : β word =
      if dimindex (:β) ≤ dimindex (:α) then n2w n : β word
      else n2w (BITS (dimindex (:α) - 1) 0 n) : β word`.
    Proof length: HOL 2 lines; Lean 7 proof lines plus the 6-line private
    holSetWidth_ofNat_mod helper (about 6.5x). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "w2w_n2w" 1858
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_ofNat {widthA : Nat} {widthB : Nat}
    [NeZero widthA] [NeZero widthB] (n : Nat) :
    (BitVec.ofNat widthA n).setWidth widthB =
      if widthB ≤ widthA then (BitVec.ofNat widthB n : BitVec widthB)
      else (BitVec.ofNat widthB (holBits (widthA - 1) 0 n) : BitVec widthB) := by
  have hpos : 0 < widthA := Nat.pos_of_ne_zero (NeZero.ne widthA)
  have hbits : holBits (widthA - 1) 0 n = n % 2 ^ widthA := by
    unfold holBits holMod2exp holDiv2exp
    have hsub : widthA - 1 + 1 - 0 = widthA := by omega
    rw [hsub]
    simp
  rw [hbits]
  exact holSetWidth_ofNat_mod n

private theorem holWordExtract_zero_eq_ofNat
    {inWidth : Nat} {outWidth : Nat} [NeZero inWidth] [NeZero outWidth]
    (a : BitVec inWidth) (h : Nat) :
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 a =
      (BitVec.ofNat outWidth
        (a.toNat % 2 ^ (min h (inWidth - 1) + 1)) : BitVec outWidth) := by
  unfold holWordExtractWidth
  rw [holWordBits_zero_eq_ofNat h a, holSetWidth_ofNat_mod]
  have hposI : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
  have hmI : min h (inWidth - 1) + 1 ≤ inWidth := by
    have hle := min_le_right h (inWidth - 1)
    omega
  have hlt : a.toNat % 2 ^ (min h (inWidth - 1) + 1) < 2 ^ inWidth := by
    have hlt' := Nat.mod_lt a.toNat (Nat.two_pow_pos (min h (inWidth - 1) + 1))
    exact Nat.lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) hmI)
  by_cases hle : outWidth ≤ inWidth
  · rw [ite_eq_left hle]
  · rw [ite_eq_right hle, Nat.mod_eq_of_lt hlt]

private theorem mod_two_pow_min (n a b : Nat) :
    (n % 2 ^ a) % 2 ^ b = n % 2 ^ (min a b) := by
  by_cases hab : b ≤ a
  · rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hab), min_eq_right hab]
  · have hba : a ≤ b := Nat.le_of_not_le hab
    have hlt : n % 2 ^ a < 2 ^ b :=
      Nat.lt_of_lt_of_le (Nat.mod_lt n (Nat.two_pow_pos a))
        (Nat.pow_le_pow_right (by decide) hba)
    rw [Nat.mod_eq_of_lt hlt, min_eq_left hba]

private theorem holWordExtract_zero_eq_setWidth
    {inWidth : Nat} {outWidth : Nat} [NeZero inWidth] [NeZero outWidth]
    (a : BitVec inWidth) (h : Nat) (hh : outWidth - 1 ≤ h)
    (hle : outWidth ≤ inWidth) :
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 a =
      a.setWidth outWidth := by
  rw [holWordExtract_zero_eq_ofNat a h]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have hposO : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
  have hm : outWidth ≤ min h (inWidth - 1) + 1 := by
    have h1 : outWidth - 1 ≤ min h (inWidth - 1) := by
      apply le_min
      · exact hh
      · omega
    omega
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hm)]

private theorem holSetWidth_add {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth)
    (hle : outWidth ≤ inWidth) :
    (a + b).setWidth outWidth =
      (a.setWidth outWidth : BitVec outWidth) +
        (b.setWidth outWidth : BitVec outWidth) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle)]
  rw [Nat.add_mod]

private theorem holSetWidth_mul {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth)
    (hle : outWidth ≤ inWidth) :
    (a * b).setWidth outWidth =
      (a.setWidth outWidth : BitVec outWidth) *
        (b.setWidth outWidth : BitVec outWidth) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_mul,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hle)]
  rw [Nat.mul_mod]

/-- Original `WORD_w2w_OVER_ADD` (`wordsScript.sml:2330`):
    `w2w (a + b) = (dimindex (:α) - 1 -- 0) (w2w a + w2w b)`.
    Proof length: HOL 1-line `tac` (about 9 expanded); Lean 32 proof lines plus
    the private holWordBits_zero_eq_ofNat (9) and mod_two_pow_min (7) helpers
    (48 lines, about 5.3x expanded; 32x the script). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_w2w_OVER_ADD" 2330
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_over_add {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth) :
    ((a + b).setWidth outWidth : BitVec outWidth) =
      holWordBits (inWidth - 1) 0
        ((a.setWidth outWidth : BitVec outWidth) +
          (b.setWidth outWidth : BitVec outWidth)) := by
  rw [holWordBits_zero_eq_ofNat (inWidth - 1)]
  apply BitVec.eq_of_toNat_eq
  have hmin : min (inWidth - 1) (outWidth - 1) + 1 = min inWidth outWidth := by
    have hposI : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
    have hposO : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
    omega
  simp only [hmin, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_add]
  have hminle : min inWidth outWidth ≤ outWidth := min_le_right _ _
  have hmin2 : min outWidth (min inWidth outWidth) = min inWidth outWidth :=
    min_eq_right hminle
  rw [mod_two_pow_min (a.toNat + b.toNat) inWidth outWidth]
  rw [mod_two_pow_min (a.toNat % 2 ^ outWidth + b.toNat % 2 ^ outWidth)
    outWidth (min inWidth outWidth), hmin2]
  have hlt : (a.toNat % 2 ^ outWidth + b.toNat % 2 ^ outWidth) %
      2 ^ min inWidth outWidth < 2 ^ outWidth := by
    have hlt' := Nat.mod_lt (a.toNat % 2 ^ outWidth + b.toNat % 2 ^ outWidth)
      (Nat.two_pow_pos (min inWidth outWidth))
    exact Nat.lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) hminle)
  rw [Nat.mod_eq_of_lt hlt]
  have hN_lhs : (a.toNat % 2 ^ outWidth + b.toNat % 2 ^ outWidth) %
      2 ^ min inWidth outWidth =
      (a.toNat % 2 ^ min inWidth outWidth +
        b.toNat % 2 ^ min inWidth outWidth) % 2 ^ min inWidth outWidth := by
    rw [Nat.add_mod (a.toNat % 2 ^ outWidth) (b.toNat % 2 ^ outWidth)
      (2 ^ min inWidth outWidth)]
    rw [mod_two_pow_min a.toNat outWidth (min inWidth outWidth), hmin2,
      mod_two_pow_min b.toNat outWidth (min inWidth outWidth), hmin2]
  have hN_rhs : (a.toNat + b.toNat) % 2 ^ min inWidth outWidth =
      (a.toNat % 2 ^ min inWidth outWidth +
        b.toNat % 2 ^ min inWidth outWidth) % 2 ^ min inWidth outWidth :=
    Nat.add_mod a.toNat b.toNat (2 ^ min inWidth outWidth)
  exact hN_rhs.trans hN_lhs.symm

/-- Original `WORD_w2w_OVER_MUL` (`wordsScript.sml:2336`):
    `w2w (a * b) = (dimindex (:α) - 1 -- 0) (w2w a * w2w b)`.
    Proof length: HOL 1-line `tac` (about 9 expanded); Lean 32 proof lines plus
    the private holWordBits_zero_eq_ofNat (9) and mod_two_pow_min (7) helpers
    (48 lines, about 5.3x expanded; 32x the script). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_w2w_OVER_MUL" 2336
  (words_as_type_indexed_bitvec)]
theorem holSetWidth_over_mul {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth) :
    ((a * b).setWidth outWidth : BitVec outWidth) =
      holWordBits (inWidth - 1) 0
        ((a.setWidth outWidth : BitVec outWidth) *
          (b.setWidth outWidth : BitVec outWidth)) := by
  rw [holWordBits_zero_eq_ofNat (inWidth - 1)]
  apply BitVec.eq_of_toNat_eq
  have hmin : min (inWidth - 1) (outWidth - 1) + 1 = min inWidth outWidth := by
    have hposI : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
    have hposO : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
    omega
  simp only [hmin, BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have hminle : min inWidth outWidth ≤ outWidth := min_le_right _ _
  have hmin2 : min outWidth (min inWidth outWidth) = min inWidth outWidth :=
    min_eq_right hminle
  rw [mod_two_pow_min (a.toNat * b.toNat) inWidth outWidth]
  rw [mod_two_pow_min (a.toNat % 2 ^ outWidth * (b.toNat % 2 ^ outWidth))
    outWidth (min inWidth outWidth), hmin2]
  have hlt : (a.toNat % 2 ^ outWidth * (b.toNat % 2 ^ outWidth)) %
      2 ^ min inWidth outWidth < 2 ^ outWidth := by
    have hlt' := Nat.mod_lt (a.toNat % 2 ^ outWidth * (b.toNat % 2 ^ outWidth))
      (Nat.two_pow_pos (min inWidth outWidth))
    exact Nat.lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) hminle)
  rw [Nat.mod_eq_of_lt hlt]
  have hN_lhs : (a.toNat % 2 ^ outWidth * (b.toNat % 2 ^ outWidth)) %
      2 ^ min inWidth outWidth =
      (a.toNat % 2 ^ min inWidth outWidth *
        (b.toNat % 2 ^ min inWidth outWidth)) % 2 ^ min inWidth outWidth := by
    rw [Nat.mul_mod (a.toNat % 2 ^ outWidth) (b.toNat % 2 ^ outWidth)
      (2 ^ min inWidth outWidth)]
    rw [mod_two_pow_min a.toNat outWidth (min inWidth outWidth), hmin2,
      mod_two_pow_min b.toNat outWidth (min inWidth outWidth), hmin2]
  have hN_rhs : (a.toNat * b.toNat) % 2 ^ min inWidth outWidth =
      (a.toNat % 2 ^ min inWidth outWidth *
        (b.toNat % 2 ^ min inWidth outWidth)) % 2 ^ min inWidth outWidth :=
    Nat.mul_mod a.toNat b.toNat (2 ^ min inWidth outWidth)
  exact hN_rhs.trans hN_lhs.symm

/-- Original `WORD_EXTRACT_OVER_ADD` (`wordsScript.sml:2342`):
    `dimindex (:β) - 1 ≤ h ∧ dimindex (:β) ≤ dimindex (:α) ⇒
      (h >< 0) (a + b) = (h >< 0) a + (h >< 0) b`.
    Proof length: HOL 1-line `tac`; Lean 5 proof lines (about 5x) plus the
    private holWordExtract_zero_eq_setWidth (11) and holSetWidth_add (5)
    helpers (21 lines with helpers). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_OVER_ADD" 2342
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_over_add {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth) (h : Nat)
    (hh : outWidth - 1 ≤ h ∧ outWidth ≤ inWidth) :
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0
        (a + b) =
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 a +
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 b := by
  obtain ⟨hh1, hh2⟩ := hh
  rw [holWordExtract_zero_eq_setWidth (a + b) h hh1 hh2,
    holWordExtract_zero_eq_setWidth a h hh1 hh2,
    holWordExtract_zero_eq_setWidth b h hh1 hh2]
  exact holSetWidth_add a b hh2

/-- Original `WORD_EXTRACT_OVER_MUL` (`wordsScript.sml:2350`):
    `dimindex (:β) - 1 ≤ h ∧ dimindex (:β) ≤ dimindex (:α) ⇒
      (h >< 0) (a * b) = (h >< 0) a * (h >< 0) b`.
    Proof length: HOL 1-line `tac`; Lean 5 proof lines (about 5x) plus the
    private holWordExtract_zero_eq_setWidth (11) and holSetWidth_mul (5)
    helpers (21 lines with helpers). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_OVER_MUL" 2350
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_over_mul {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth) (h : Nat)
    (hh : outWidth - 1 ≤ h ∧ outWidth ≤ inWidth) :
    holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0
        (a * b) =
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 a *
        holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 b := by
  obtain ⟨hh1, hh2⟩ := hh
  rw [holWordExtract_zero_eq_setWidth (a * b) h hh1 hh2,
    holWordExtract_zero_eq_setWidth a h hh1 hh2,
    holWordExtract_zero_eq_setWidth b h hh1 hh2]
  exact holSetWidth_mul a b hh2

/-- Original `WORD_EXTRACT_OVER_ADD2` (`wordsScript.sml:2358`):
    `h < dimindex (:α) ⇒
      (h >< 0) ((h >< 0) a + (h >< 0) b) = (h >< 0) (a + b)`.
    Proof length: HOL 1-line `tac` plus a short tail (about 10 expanded);
    Lean 36 proof lines plus the private holWordExtract_zero_eq_ofNat (12) and
    mod_two_pow_min (7) helpers (55 lines; about 5.5x expanded). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_OVER_ADD2" 2358
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_over_add2 {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth) (h : Nat)
    (hh : h < inWidth) :
    holWordExtractWidth (inWidth := outWidth) (outWidth := outWidth) h 0
        (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 a +
          holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 b) =
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0
        (a + b) := by
  have hminI : min h (inWidth - 1) + 1 = h + 1 := by
    have hposI : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
    rw [min_eq_left (by omega)]
  have hminO : min h (outWidth - 1) + 1 = min (h + 1) outWidth := by
    have hposO : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
    omega
  rw [holWordExtract_zero_eq_ofNat
      (inWidth := outWidth) (outWidth := outWidth) _ h,
    holWordExtract_zero_eq_ofNat a h,
    holWordExtract_zero_eq_ofNat b h,
    holWordExtract_zero_eq_ofNat (a + b) h,
    hminI, hminO]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_add]
  set k := min (h + 1) outWidth with hk
  have hkO : k ≤ outWidth := by
    rw [hk]
    exact min_le_right _ _
  have hkI : k ≤ inWidth := by
    have hle : min (h + 1) outWidth ≤ h + 1 := min_le_left _ _
    rw [← hk] at hle
    omega
  rw [mod_two_pow_min a.toNat (h + 1) outWidth, ← hk]
  rw [mod_two_pow_min b.toNat (h + 1) outWidth, ← hk]
  rw [mod_two_pow_min
    (a.toNat % 2 ^ k + b.toNat % 2 ^ k) outWidth k, min_eq_right hkO]
  have hlt : (a.toNat % 2 ^ k + b.toNat % 2 ^ k) % 2 ^ k < 2 ^ outWidth := by
    have hlt' := Nat.mod_lt (a.toNat % 2 ^ k + b.toNat % 2 ^ k)
      (Nat.two_pow_pos k)
    exact Nat.lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) hkO)
  rw [Nat.mod_eq_of_lt hlt]
  rw [← Nat.add_mod]
  rw [mod_two_pow_min (a.toNat + b.toNat) inWidth (h + 1)]
  have hleI : h + 1 ≤ inWidth := by omega
  rw [min_eq_right hleI]
  rw [mod_two_pow_min (a.toNat + b.toNat) (h + 1) outWidth, ← hk]

/-- Original `WORD_EXTRACT_OVER_MUL2` (`wordsScript.sml:2367`):
    `h < dimindex (:α) ⇒
      (h >< 0) ((h >< 0) a * (h >< 0) b) = (h >< 0) (a * b)`.
    Proof length: HOL 1-line `tac` plus a short tail (about 10 expanded);
    Lean 37 proof lines plus the private holWordExtract_zero_eq_ofNat (12) and
    mod_two_pow_min (7) helpers (56 lines; about 5.6x expanded). -/
@[hol "HOL/src/n-bit/wordsScript.sml" "WORD_EXTRACT_OVER_MUL2" 2367
  (words_as_type_indexed_bitvec)]
theorem holWordExtract_over_mul2 {inWidth : Nat} {outWidth : Nat}
    [NeZero inWidth] [NeZero outWidth] (a b : BitVec inWidth) (h : Nat)
    (hh : h < inWidth) :
    holWordExtractWidth (inWidth := outWidth) (outWidth := outWidth) h 0
        (holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 a *
          holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0 b) =
      holWordExtractWidth (inWidth := inWidth) (outWidth := outWidth) h 0
        (a * b) := by
  have hminI : min h (inWidth - 1) + 1 = h + 1 := by
    have hposI : 0 < inWidth := Nat.pos_of_ne_zero (NeZero.ne inWidth)
    rw [min_eq_left (by omega)]
  have hminO : min h (outWidth - 1) + 1 = min (h + 1) outWidth := by
    have hposO : 0 < outWidth := Nat.pos_of_ne_zero (NeZero.ne outWidth)
    omega
  rw [holWordExtract_zero_eq_ofNat
      (inWidth := outWidth) (outWidth := outWidth) _ h,
    holWordExtract_zero_eq_ofNat a h,
    holWordExtract_zero_eq_ofNat b h,
    holWordExtract_zero_eq_ofNat (a * b) h,
    hminI, hminO]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat, BitVec.toNat_mul]
  set k := min (h + 1) outWidth with hk
  have hkO : k ≤ outWidth := by
    rw [hk]
    exact min_le_right _ _
  have hkI : k ≤ inWidth := by
    have hle : min (h + 1) outWidth ≤ h + 1 := min_le_left _ _
    rw [← hk] at hle
    omega
  rw [mod_two_pow_min a.toNat (h + 1) outWidth, ← hk]
  rw [mod_two_pow_min b.toNat (h + 1) outWidth, ← hk]
  rw [mod_two_pow_min
    (a.toNat % 2 ^ k * (b.toNat % 2 ^ k)) outWidth k, min_eq_right hkO]
  have hlt : (a.toNat % 2 ^ k * (b.toNat % 2 ^ k)) % 2 ^ k < 2 ^ outWidth := by
    have hlt' := Nat.mod_lt (a.toNat % 2 ^ k * (b.toNat % 2 ^ k))
      (Nat.two_pow_pos k)
    exact Nat.lt_of_lt_of_le hlt' (Nat.pow_le_pow_right (by decide) hkO)
  rw [Nat.mod_eq_of_lt hlt]
  rw [← Nat.mul_mod]
  rw [mod_two_pow_min (a.toNat * b.toNat) inWidth (h + 1)]
  have hleI : h + 1 ≤ inWidth := by omega
  rw [min_eq_right hleI]
  rw [mod_two_pow_min (a.toNat * b.toNat) (h + 1) outWidth, ← hk]

end Flapjack
