module

public import Flapjack.HolRef
public import Mathlib.Data.BitVec

@[expose] public section

/-!
# HOL shift helpers (`cakeml/misc/miscScript.sml:2650-2717`)

`shift_left`, `shift_right`, `arith_shift_right` are type-indexed `'a word`
helpers that apply a shift in power-of-two steps; `any_word64_ror` is the
`word64` rotation helper. HOL's `<<`, `>>>`, `>>` and `word_ror` are the
`BitVec` shift and rotate operations.
-/

namespace Flapjack

/-- Original `shift_left_def`: shift left by up to `dimindex (:α)` in
    power-of-two steps. -/
@[hol "cakeml/misc/miscScript.sml" "shift_left_def" (words_as_type_indexed_bitvec)]
def shiftLeftHOL {width : Nat} [NeZero width] (a : BitVec width) (n : Nat) : BitVec width :=
  if n = 0 then a
  else if a = 0 ∨ n > width then 0
  else if n > 32 then shiftLeftHOL (a <<< 32) (n - 32)
  else if n > 16 then shiftLeftHOL (a <<< 16) (n - 16)
  else if n > 8 then shiftLeftHOL (a <<< 8) (n - 8)
  else shiftLeftHOL (a <<< 1) (n - 1)
termination_by n
decreasing_by all_goals omega

/-- Original `shift_right_def`: logical shift right in power-of-two steps. -/
@[hol "cakeml/misc/miscScript.sml" "shift_right_def" (words_as_type_indexed_bitvec)]
def shiftRightHOL {width : Nat} [NeZero width] (a : BitVec width) (n : Nat) : BitVec width :=
  if n = 0 then a
  else if a = 0 ∨ n > width then 0
  else if n > 32 then shiftRightHOL (a >>> 32) (n - 32)
  else if n > 16 then shiftRightHOL (a >>> 16) (n - 16)
  else if n > 8 then shiftRightHOL (a >>> 8) (n - 8)
  else shiftRightHOL (a >>> 1) (n - 1)
termination_by n
decreasing_by all_goals omega

/-- Original `arith_shift_right_def`: arithmetic shift right in power-of-two
    steps, filling with the sign bit. -/
@[hol "cakeml/misc/miscScript.sml" "arith_shift_right_def" (words_as_type_indexed_bitvec)]
def arithShiftRightHOL {width : Nat} [NeZero width] (a : BitVec width) (n : Nat) :
    BitVec width :=
  if n = 0 then a
  else if a = 0 ∨ (n > width ∧ a.msb = false) then 0
  else if a = -1 ∨ (n > width ∧ a.msb = true) then -1
  else if n > 32 then arithShiftRightHOL (a.sshiftRight 32) (n - 32)
  else if n > 16 then arithShiftRightHOL (a.sshiftRight 16) (n - 16)
  else if n > 8 then arithShiftRightHOL (a.sshiftRight 8) (n - 8)
  else arithShiftRightHOL (a.sshiftRight 1) (n - 1)
termination_by n
decreasing_by all_goals omega

/-- Original `any_word64_ror_def`: rotate right a `word64` by any amount in
    power-of-two steps. -/
@[hol "cakeml/misc/miscScript.sml" "any_word64_ror_def"]
def anyWord64RorHOL (a : BitVec 64) (n : Nat) : BitVec 64 :=
  if 64 ≤ n then anyWord64RorHOL a (n - 64)
  else if 32 ≤ n then anyWord64RorHOL (a.rotateRight 32) (n - 32)
  else if 16 ≤ n then anyWord64RorHOL (a.rotateRight 16) (n - 16)
  else if 8 ≤ n then anyWord64RorHOL (a.rotateRight 8) (n - 8)
  else if 4 ≤ n then anyWord64RorHOL (a.rotateRight 4) (n - 4)
  else if 2 ≤ n then anyWord64RorHOL (a.rotateRight 2) (n - 2)
  else if 1 ≤ n then a.rotateRight 1
  else a
termination_by n
decreasing_by all_goals omega

/-- Two successive `rotateRightAux` steps compose when the amounts fit in the
    width. HOL's `word_ror_def` and `CART_EQ` collapse this composition. -/
private theorem rotateRightAux_comp (a : BitVec 64) (m k : Nat) (h : m + k ≤ 64) :
    BitVec.rotateRightAux (BitVec.rotateRightAux a m) k =
      BitVec.rotateRightAux a (m + k) := by
  ext i hi
  simp only [BitVec.rotateRightAux, BitVec.getElem_or, BitVec.getElem_ushiftRight,
    BitVec.getElem_shiftLeft, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_shiftLeft]
  grind

/-- Below the width, `rotateRight` is the plain auxiliary rotation. -/
private theorem rotateRight_eq_aux {a : BitVec 64} {n : Nat} (hn : n < 64) :
    a.rotateRight n = BitVec.rotateRightAux a n := by
  simp [BitVec.rotateRight, Nat.mod_eq_of_lt hn]

/-- `any_word64_ror` performs the same rotation as `word_ror`, by strong
    induction on the rotation amount. -/
private theorem anyWord64RorHOL_eq_aux (n : Nat) :
    ∀ a : BitVec 64, a.rotateRight n = anyWord64RorHOL a n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rw [anyWord64RorHOL]
    split
    · rename_i h64
      rw [← ih (n - 64) (by omega)]
      have hmod : n % 64 = (n - 64) % 64 := by omega
      rw [BitVec.rotateRight, BitVec.rotateRight, hmod]
    · rename_i h64
      split
      · rename_i h32
        rw [← ih (n - 32) (by omega)]
        rw [rotateRight_eq_aux (show n < 64 by omega)]
        rw [rotateRight_eq_aux (show n - 32 < 64 by omega)]
        rw [rotateRight_eq_aux (show 32 < 64 by omega)]
        rw [rotateRightAux_comp a 32 (n - 32) (by omega)]
        congr 1
        omega
      · rename_i h32
        split
        · rename_i h16
          rw [← ih (n - 16) (by omega)]
          rw [rotateRight_eq_aux (show n < 64 by omega)]
          rw [rotateRight_eq_aux (show n - 16 < 64 by omega)]
          rw [rotateRight_eq_aux (show 16 < 64 by omega)]
          rw [rotateRightAux_comp a 16 (n - 16) (by omega)]
          congr 1
          omega
        · rename_i h16
          split
          · rename_i h8
            rw [← ih (n - 8) (by omega)]
            rw [rotateRight_eq_aux (show n < 64 by omega)]
            rw [rotateRight_eq_aux (show n - 8 < 64 by omega)]
            rw [rotateRight_eq_aux (show 8 < 64 by omega)]
            rw [rotateRightAux_comp a 8 (n - 8) (by omega)]
            congr 1
            omega
          · rename_i h8
            split
            · rename_i h4
              rw [← ih (n - 4) (by omega)]
              rw [rotateRight_eq_aux (show n < 64 by omega)]
              rw [rotateRight_eq_aux (show n - 4 < 64 by omega)]
              rw [rotateRight_eq_aux (show 4 < 64 by omega)]
              rw [rotateRightAux_comp a 4 (n - 4) (by omega)]
              congr 1
              omega
            · rename_i h4
              split
              · rename_i h2
                rw [← ih (n - 2) (by omega)]
                rw [rotateRight_eq_aux (show n < 64 by omega)]
                rw [rotateRight_eq_aux (show n - 2 < 64 by omega)]
                rw [rotateRight_eq_aux (show 2 < 64 by omega)]
                rw [rotateRightAux_comp a 2 (n - 2) (by omega)]
                congr 1
                omega
              · rename_i h2
                split
                · rename_i h1
                  rw [rotateRight_eq_aux (show n < 64 by omega)]
                  rw [rotateRight_eq_aux (show 1 < 64 by omega)]
                  rw [show n = 1 by omega]
                · rename_i h1
                  rw [show n = 0 by omega]
                  simp [BitVec.rotateRight, BitVec.rotateRightAux]

/-- Original `word_ror_eq_any_word64_ror`: the power-of-two-step rotation equals
    `word_ror`. Length note: about 3.6x the 11-line HOL proof; the extra lines
    are the explicit per-step composition of `BitVec.rotateRightAux` and the
    bit-level case analysis that HOL's `CART_EQ`/`word_ror_def` simplification
    collapses. -/
@[hol "cakeml/misc/miscScript.sml" "word_ror_eq_any_word64_ror"]
theorem anyWord64RorHOL_eq (a : BitVec 64) (n : Nat) :
    a.rotateRight n = anyWord64RorHOL a n :=
  anyWord64RorHOL_eq_aux n a

/-- Left shifts compose: shifting by `m` then `k` is shifting by `m + k`. -/
theorem shiftLeft_add {width : Nat} (a : BitVec width) (m k : Nat) :
    (a <<< m) <<< k = a <<< (m + k) :=
  (BitVec.shiftLeft_add a m k).symm

/-- A left shift by at least the width is zero. -/
theorem shiftLeft_eq_zero_of_le {width : Nat} (a : BitVec width) {n : Nat} (h : width ≤ n) :
    a <<< n = 0 := by
  have hdvd : 2 ^ width ∣ a.toNat * 2 ^ n :=
    dvd_trans (Nat.pow_dvd_pow 2 h) (Nat.dvd_mul_left (2 ^ n) a.toNat)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_zero_of_dvd hdvd]
  simp

/-- Logical right shifts compose: shifting by `m` then `k` is shifting by
    `m + k`. -/
theorem ushiftRight_add {width : Nat} (a : BitVec width) (m k : Nat) :
    (a >>> m) >>> k = a >>> (m + k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight]
  rw [Nat.shiftRight_add]

private theorem shiftLeftHOL_eq_aux {width : Nat} [NeZero width] (n : Nat) :
    ∀ a : BitVec width, shiftLeftHOL a n = a <<< n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rw [shiftLeftHOL]
    split
    · rename_i hn0
      rw [hn0]
      simp
    · rename_i _hn
      split
      · rename_i hz
        rcases hz with ha | hgt
        · subst ha
          simp
        · exact (shiftLeft_eq_zero_of_le a (by omega)).symm
      · rename_i _hz
        split
        · rename_i _h32
          rw [ih (n - 32) (by omega) (a <<< 32), shiftLeft_add]
          congr 1
          omega
        · rename_i _h32
          split
          · rename_i _h16
            rw [ih (n - 16) (by omega) (a <<< 16), shiftLeft_add]
            congr 1
            omega
          · rename_i _h16
            split
            · rename_i _h8
              rw [ih (n - 8) (by omega) (a <<< 8), shiftLeft_add]
              congr 1
              omega
            · rename_i _h8
              rw [ih (n - 1) (by omega) (a <<< 1), shiftLeft_add]
              congr 1
              omega

/-- Original `shift_left_rwt`: the power-of-two-step shift equals `<<`. -/
@[hol "cakeml/misc/miscScript.sml" "shift_left_rwt" (words_as_type_indexed_bitvec)]
theorem shiftLeftHOL_eq {width : Nat} [NeZero width] (a : BitVec width) (n : Nat) :
    shiftLeftHOL a n = a <<< n :=
  shiftLeftHOL_eq_aux n a

private theorem shiftRightHOL_eq_aux {width : Nat} [NeZero width] (n : Nat) :
    ∀ a : BitVec width, shiftRightHOL a n = a >>> n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rw [shiftRightHOL]
    split
    · rename_i hn0
      rw [hn0]
      simp
    · rename_i _hn
      split
      · rename_i hz
        rcases hz with ha | hgt
        · subst ha
          simp
        · exact (BitVec.ushiftRight_eq_zero (by omega)).symm
      · rename_i _hz
        split
        · rename_i _h32
          rw [ih (n - 32) (by omega) (a >>> 32), ushiftRight_add]
          congr 1
          omega
        · rename_i _h32
          split
          · rename_i _h16
            rw [ih (n - 16) (by omega) (a >>> 16), ushiftRight_add]
            congr 1
            omega
          · rename_i _h16
            split
            · rename_i _h8
              rw [ih (n - 8) (by omega) (a >>> 8), ushiftRight_add]
              congr 1
              omega
            · rename_i _h8
              rw [ih (n - 1) (by omega) (a >>> 1), ushiftRight_add]
              congr 1
              omega

/-- Original `shift_right_rwt`: the power-of-two-step logical shift equals
    `>>>`. -/
@[hol "cakeml/misc/miscScript.sml" "shift_right_rwt" (words_as_type_indexed_bitvec)]
theorem shiftRightHOL_eq {width : Nat} [NeZero width] (a : BitVec width) (n : Nat) :
    shiftRightHOL a n = a >>> n :=
  shiftRightHOL_eq_aux n a

/-- Arithmetic shift right of all-ones is all-ones. -/
theorem negOne_sshiftRight {width : Nat} [NeZero width] (n : Nat) :
    (-1#width : BitVec width).sshiftRight n = -1#width := by
  rw [BitVec.sshiftRight_eq]
  have hw : 0 < width := Nat.pos_of_ne_zero (NeZero.ne width)
  have h : ((-1 : Int) >>> n) = -1 := by
    show Int.negSucc 0 >>> n = Int.negSucc 0
    rw [Int.negSucc_shiftRight]
    simp
  simp [BitVec.neg_one_eq_allOnes, hw, h, BitVec.ofInt_neg]

private theorem arithShiftRightHOL_eq_aux {width : Nat} [NeZero width] (n : Nat) :
    ∀ a : BitVec width, arithShiftRightHOL a n = a.sshiftRight n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    rw [arithShiftRightHOL]
    split
    · rename_i hn0
      rw [hn0]
      simp
    · rename_i _hn
      split
      · rename_i hz
        rcases hz with ha | ⟨hgt, hmsb⟩
        · subst ha
          simp
        · rw [BitVec.sshiftRight_eq_of_msb_false hmsb,
            BitVec.ushiftRight_eq_zero (by omega)]
          rfl
      · rename_i _hz
        split
        · rename_i hneg
          rcases hneg with hneg1 | ⟨hgt, hmsb⟩
          · rw [hneg1]
            exact (negOne_sshiftRight n).symm
          · rw [BitVec.sshiftRight_eq_of_msb_true hmsb,
              BitVec.ushiftRight_eq_zero (by omega)]
            simp [BitVec.neg_one_eq_allOnes]
        · rename_i _hneg
          split
          · rename_i _h32
            rw [ih (n - 32) (by omega) (a.sshiftRight 32), ← BitVec.sshiftRight_add]
            congr 1
            omega
          · rename_i _h32
            split
            · rename_i _h16
              rw [ih (n - 16) (by omega) (a.sshiftRight 16), ← BitVec.sshiftRight_add]
              congr 1
              omega
            · rename_i _h16
              split
              · rename_i _h8
                rw [ih (n - 8) (by omega) (a.sshiftRight 8), ← BitVec.sshiftRight_add]
                congr 1
                omega
              · rename_i _h8
                rw [ih (n - 1) (by omega) (a.sshiftRight 1), ← BitVec.sshiftRight_add]
                congr 1
                omega

/-- Original `arith_shift_right_rwt`: the power-of-two-step arithmetic shift
    equals `sshiftRight`. -/
@[hol "cakeml/misc/miscScript.sml" "arith_shift_right_rwt" (words_as_type_indexed_bitvec)]
theorem arithShiftRightHOL_eq {width : Nat} [NeZero width] (a : BitVec width) (n : Nat) :
    arithShiftRightHOL a n = a.sshiftRight n :=
  arithShiftRightHOL_eq_aux n a

end Flapjack
