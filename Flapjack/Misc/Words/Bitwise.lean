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

end Flapjack
