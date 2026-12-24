module

public import Flapjack.Compiler.Encoders.Arm8.Target
public import Flapjack.Compiler.Encoders.Arm8.L3.Defs

@[expose] public section

/-! Structural facts about the ARMv8 encoder.

`arm8_targetProofScript.sml` begins with length lemmas for `arm8_encode` and `arm8_enc`
(`length_arm8_encode`, `length_arm8_enc`, `arm8_encode_not_nil`, `arm8_encoding`) before
the state-transition proof of `arm8_encoder_correct`.  This module also contains the
first semantic helper lemmas, `Decode_EncodeBitMask` (word64 conjunct) and `mul_long`.
Only `mul_long`, `hsb_compute` and `v2w_Ones` are tagged: each is a fixed-width
bit-vector identity, so `word64`/`word128`/`word7`/`word6`, `n2w`, `w2n`, `w2w`,
`v2w`, `w2i` and `127 >< 64` are rendered exactly by `BitVec 64`/`BitVec 128`/
`BitVec 7`/`BitVec 6`, `BitVec.ofNat`, `toNat`, `zeroExtend`, `holV2w`,
`BitVec.toInt` and `extractLsb' 64 64`. The structural lemmas are not tagged
because HOL's range over the full L3 `arm8$instruction` datatype while `Insn` here
is the subset that `arm8_ast` emits, and `encodeBytes` replaces HOL's
`arm8_encode` `BadCode` result with its four zero bytes; `Decode_EncodeBitMask` is
not tagged because only its word64 conjunct is stated and the decoded word is
given as `w.toNat`.

The main `arm8_encoder_correct` theorem is not ported: it needs the ARMv8 L3 machine
semantics (`arm8Script.sml` and `arm8_stepScript.sml`), which Flapjack does not yet
contain.  Source-to-assembly parity is checked instead by
`Flapjack/Test/Arm8Parity.lean`. -/
namespace Flapjack.Compiler.Encoders.Arm8

open Flapjack Compiler.Encoders.Asm Compiler.Encoders.AsmSem
open Flapjack.Compiler.Encoders.Arm8.L3

/-- `arm8_encode` produces exactly four bytes for every instruction, including the
`BadCode` case (four zero bytes). -/
theorem length_encodeBytes (i : Insn) : (encodeBytes i).length = 4 := by
  unfold encodeBytes
  split <;> simp [wordBytes]

/-- `length_arm8_enc` for a list of lowered instructions. -/
theorem length_flatMap_encodeBytes (instructions : List Insn) :
    (instructions.flatMap encodeBytes).length = 4 * instructions.length := by
  induction instructions with
  | nil => simp
  | cons i rest ih =>
      simp only [List.flatMap_cons, List.length_append, length_encodeBytes, ih,
        List.length_cons, Nat.mul_succ]
      omega

/-- `length_arm8_enc`: the lowered byte sequence has length four times the number of
lowered instructions. -/
theorem length_arm8Enc (instruction : HolAsm 64) :
    (arm8Enc instruction).length = 4 * (arm8Ast instruction).length := by
  rw [arm8Enc]
  exact length_flatMap_encodeBytes _

/-- `arm8_encode_not_nil`: every instruction encodes to a nonempty byte list. -/
theorem encodeBytes_not_nil (i : Insn) : encodeBytes i ≠ [] := by
  intro empty
  have length := length_encodeBytes i
  rw [empty] at length
  simp at length

/-- `Decode_EncodeBitMask`, word64 conjunct.  `decodeBitMasks` returns `(wmask, tmask)`
as `Nat`s, so the decoded word is stated as `w.toNat` and `v` is the T mask.  Only the
word64 half of the HOL conjunction is stated, because the Lean encoder is fixed at width
64.  The carrier difference is why this is not tagged as an exact HOL port. -/
theorem decodeEncodeBitMask (w : W) (n s r : Nat)
    (h : encodeBitMask w = some (n, s, r)) :
    ∃ v, decodeBitMasks n s r true = some (w.toNat, v) := by
  simp only [encodeBitMask] at h
  split at h <;> simp_all

/-- Exact HOL `mul_long` (`arm8_targetProofScript.sml:255`): the high 64 bits of
the 128-bit product, with `n2w`/`w2n`/`w2w`/`127 >< 64` rendered by
`BitVec.ofNat`/`toNat`/`zeroExtend`/`extractLsb' 64 64`. -/
@[hol "cakeml/compiler/encoders/arm8/proofs/arm8_targetProofScript.sml" "mul_long"]
theorem mulLong (a b : BitVec 64) :
    BitVec.ofNat 64 ((a.toNat * b.toNat) / 2^64) =
      ((a.zeroExtend 128) * (b.zeroExtend 128)).extractLsb' 64 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.extractLsb'_toNat, BitVec.toNat_mul,
    Nat.shiftRight_eq_div_pow]
  have ha : a.toNat < 2^128 := by omega
  have hb : b.toNat < 2^128 := by omega
  simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  have hlt : a.toNat * b.toNat < 2^128 := by
    calc
      a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul'' a.isLt b.isLt
      _ = 2^128 := by rw [show 128 = 64 + 64 by rfl, Nat.pow_add]
  rw [Nat.mod_eq_of_lt hlt]

/-- Exact HOL `hsb_compute` (`arm8_targetScript.sml:393-400`): the L3
`HighestSetBit` at width 7 is `-1` at zero and otherwise the 7-bit
`n2w (log2 (w2n w))` read as a signed integer, where `log2` is the target
script's halving logarithm (`arm8Log2`). -/
@[hol "cakeml/compiler/encoders/arm8/arm8_targetScript.sml" "hsb_compute"]
theorem hsbCompute (w : BitVec 7) :
    HighestSetBit (TN := 7) w =
      if w = 0 then -1 else BitVec.toInt (BitVec.ofNat 7 (arm8Log2 w.toNat)) := by
  unfold HighestSetBit holWordLog2
  have hbe : (w == BitVec.ofNat 7 0) = decide (w = 0) := rfl
  rw [hbe]
  by_cases hw : w = 0
  · simp [hw]
  · simp only [hw, decide_false, Bool.false_eq_true, ite_false]
    congr 1
    have hpos : w.toNat ≠ 0 := by
      intro h0
      exact hw (BitVec.eq_of_toNat_eq (by simpa using h0))
    rw [arm8Log2_eq_holLOG2 _ (by omega), holLOG2_eq_log2 (Nat.pos_of_ne_zero hpos)]

/-- Exact HOL `v2w_Ones` (`arm8_targetScript.sml:402-411`): the 6-bit word
obtained from `Ones n` is `n2w (2^n - 1)` at every `n`; for `n > 6` both sides
truncate modulo `2^6`, as HOL's `v2w` does. -/
@[hol "cakeml/compiler/encoders/arm8/arm8_targetScript.sml" "v2w_Ones"]
theorem v2wOnes (n : Nat) : holV2w 6 (Ones n) = BitVec.ofNat 6 (2 ^ n - 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold holV2w Flapjack.RiscV.L3.holV2w
  rw [getLsbD_holFcpWord]
  unfold Ones holPadLeft
  simp only [List.length_replicate, List.append_nil, BitVec.getLsbD_ofNat]
  by_cases h : i < n
  · have hidx : n - 1 - i < n := by omega
    simp [hi, h, hidx, Nat.testBit_two_pow_sub_one]
  · simp [hi, h, Nat.testBit_two_pow_sub_one]

/-- The `LENGTH l MOD 4 = 0` half of `arm8_encoding`, for the lowered byte list. -/
theorem length_arm8Enc_mod (instruction : HolAsm 64) :
    (arm8Enc instruction).length % 4 = 0 := by
  rw [length_arm8Enc]
  omega

/-- Flapjack structural nonemptiness of every lowered ARMv8 sequence, including
the fallback `NoOperation` used for unsupported operations. -/
theorem arm8Ast_nonempty (instruction : HolAsm 64) : arm8Ast instruction ≠ [] := by
  cases instruction <;> simp only [arm8Ast, arm8Inst, loadStoreAst] <;>
    (try (repeat' split)) <;> simp

/-- The byte sequence is nonempty on every source instruction. -/
theorem arm8Enc_nonempty (instruction : HolAsm 64) : arm8Enc instruction ≠ [] := by
  unfold arm8Enc
  intro h
  have hl := congrArg List.length h
  rw [length_flatMap_encodeBytes, List.length_nil] at hl
  have hp := List.length_pos_iff.mpr (arm8Ast_nonempty instruction)
  omega

/-- `arm8_encoding` nonemptiness half, for the lowered byte list. -/
theorem length_arm8Enc_pos (instruction : HolAsm 64) : 0 < (arm8Enc instruction).length := by
  rw [length_arm8Enc]
  have := List.length_pos_iff.mpr (arm8Ast_nonempty instruction)
  omega

/-- Concrete `arm8_ast` equations for the branch forms. -/
@[simp] theorem arm8Ast_jump (target : BitVec 64) :
    arm8Ast (.jump target) = [.branchImmediate target false] := rfl
@[simp] theorem arm8Ast_call (target : BitVec 64) :
    arm8Ast (.call target) = [.branchImmediate target true] := rfl
@[simp] theorem arm8Ast_jumpReg (register : Nat) :
    arm8Ast (.jumpReg register) = [.branchRegister register .jmp] := rfl
@[simp] theorem arm8Ast_jumpCmp (cmp : Cmp) (r : Nat) (ri : HolRegImm 64)
    (target : BitVec 64) :
    arm8Ast (.jumpCmp cmp r ri target) = (match ri with
      | .reg right =>
          [if Compiler.Encoders.AsmSem.isTest cmp = true then
              .logicalShiftedRegister .and false true .lsl 0 right r 31
            else .addSubShiftedRegister true true .lsl right 0 r 31,
            .branchConditional (target - 4) (cmpCond cmp)]
      | .imm value =>
          [if Compiler.Encoders.AsmSem.isTest cmp = true then
              .logicalImmediate .and true value r 31
            else .addSubImmediate true true value r 31,
            .branchConditional (target - 4) (cmpCond cmp)]) := by
  cases ri <;> rfl

/-- Concrete `arm8_ast` equation for long/short `Loc` lowering. -/
@[simp] theorem arm8Ast_loc (register : Nat) (offset : BitVec 64) :
    arm8Ast (.loc register offset) =
      (if fitsSigned 20 offset = true then [.address false offset register]
       else [.address false 0 register,
         .moveWide .k 0 (offset.toNat % 65536) temp,
         .moveWide .k 1 ((offset >>> 16).toNat % 65536) temp,
         .moveWide .k 2 ((offset >>> 32).toNat % 65536) temp,
         .moveWide .k 3 ((offset >>> 48).toNat % 65536) temp,
         .addSubShiftedRegister false false .lsl temp 0 register register]) := rfl

/-- `fitsSigned 20` is exactly the signed 20-bit range. -/
theorem fitsSigned20_toInt (value : BitVec 64) :
    fitsSigned 20 value = true ↔
      -(2 ^ 19 : Int) ≤ value.toInt ∧ value.toInt ≤ 2 ^ 19 - 1 := by
  unfold fitsSigned sextValue
  simp only [decide_eq_true_eq]
  split <;> simp [BitVec.toInt] <;> omega

end Flapjack.Compiler.Encoders.Arm8
