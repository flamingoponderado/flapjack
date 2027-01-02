module

public import Mathlib.Tactic
public import Flapjack.Compiler.Encoders.X64.Machine.MemFormDecodeProof

@[expose] public section

/-!
# Decoder inverses for the moves and `lea` with an index register

`decodeForm` recovers `.addr op index base disp` from its encoding: the moves with the operand
`[base + index * 2 ^ scale + disp]`, and `lea` with or without the index.
-/

namespace Flapjack.Compiler.Encoders.X64

open Flapjack Compiler.Encoders.Asm

/-! ## Encoded bytes -/

/-- The displacement of `[base+disp]`, with no byte, one byte or four. -/
abbrev dispTail (base : Nat) (disp : BitVec 64) : List (BitVec 8) :=
  if disp = 0 ∧ base % 8 ≠ 5 then []
  else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then [byte disp.toNat]
  else [byte disp.toNat, byte (disp.toNat / 256), byte (disp.toNat / 65536),
    byte (disp.toNat / 16777216)]

/-- The `mod` field for the displacement. -/
abbrev dispMod (base : Nat) (disp : BitVec 64) : Nat :=
  if disp = 0 ∧ base % 8 ≠ 5 then 0
  else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then 1 else 2

/-- ModRM, SIB and displacement of `[base + index * 2 ^ scale + disp]` with the register field
`reg`. -/
abbrev indexedTail (reg scale index base : Nat) (disp : BitVec 64) : List (BitVec 8) :=
  byte (dispMod base disp * 64 + 8 * (reg % 8) + 4) ::
    byte (scale * 64 + 8 * (index % 8) + base % 8) :: dispTail base disp

theorem sib_byte (scale index base : Nat) (hs : scale < 4) (hi : index < 8) (hb : base < 8) :
    (scale % 4) * 64 ||| ((index % 8) <<< 3 ||| base) = scale * 64 + 8 * index + base := by
  interval_cases scale <;> interval_cases index <;> interval_cases base <;> decide

theorem modRM_four (m r20 : Nat) (hm : m < 3) (hr : r20 < 8) :
    m <<< 6 ||| (r20 <<< 3 ||| 4) = m * 64 + 8 * r20 + 4 := by
  interval_cases m <;> interval_cases r20 <;> decide

/-- `eModRM` for an operand with an index register. -/
theorem eModRM_indexed (reg scale index base : Nat) (hr : reg < 16) (hs : scale < 4)
    (hi : index < 16) (hb : base < 16) (disp : BitVec 64)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    eModRM (BitVec.ofNat 4 reg) (.zm (some (scale, index)) (.regBase base) disp) =
      some (mkRex false (decide (8 ≤ reg)) (decide (8 ≤ index)) (decide (8 ≤ base)),
        indexedTail reg scale index base disp) := by
  have hreg : (BitVec.ofNat 4 reg).toNat = reg := by simp; omega
  have e1 : decide (reg / 8 = 1) = decide (8 ≤ reg) := by
    rw [decide_eq_decide]; omega
  have e2 : decide (index % 16 / 8 = 1) = decide (8 ≤ index) := by
    rw [decide_eq_decide]; omega
  have e3 : decide (base % 16 / 8 = 1) = decide (8 ≤ base) := by
    rw [decide_eq_decide]; omega
  have e4 : base % 16 % 8 = base % 8 := by omega
  have e5 : index % 16 % 8 = index % 8 := by omega
  have hsib := sib_byte scale (index % 8) (base % 8) hs (by omega) (by omega)
  rw [Nat.mod_mod] at hsib
  unfold eModRM
  dsimp only
  rw [hreg, e1, e2, e3, e4, e5, hsib]
  by_cases h0 : disp = 0 ∧ base % 8 ≠ 5
  · have hc : (decide (disp = 0) && decide (base % 8 ≠ 5)) = true := by simp [h0.1, h0.2]
    rw [ite_eq_left hc]
    have hm := modRM_four 0 (reg % 8) (by omega) (by omega)
    simp only [modField, indexedTail, dispMod, dispTail, ite_eq_left h0]
    simpa using congrArg byte hm
  · have hc : ¬ (decide (disp = 0) && decide (base % 8 ≠ 5)) = true := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq] using h0
    rw [ite_eq_right hc]
    by_cases h8 : -128 ≤ disp.toInt ∧ disp.toInt ≤ 127
    · have hm := modRM_four 1 (reg % 8) (by omega) (by omega)
      simp only [eImm8_32, eImm8, ite_eq_left h8, modField, indexedTail, dispMod, dispTail,
        ite_eq_right h0]
      simpa using congrArg byte hm
    · have hm := modRM_four 2 (reg % 8) (by omega) (by omega)
      have h32 : -(2 ^ 31 : Int) ≤ disp.toInt ∧ disp.toInt ≤ 2 ^ 31 - 1 := ⟨hlo, by omega⟩
      simp only [eImm8_32, eImm8, eImm32, ite_eq_right h8, ite_eq_left h32, modField, indexedTail,
        dispMod, dispTail, ite_eq_right h0]
      simpa using congrArg byte hm

/-- The REX prefix of a form with an index register. -/
abbrev rexByte (w r x b : Bool) : BitVec 8 :=
  byte (64 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) +
    (if b then 1 else 0))

/-- The prefixes of a 64-bit instruction. -/
theorem prefix_z64 (r x b : Bool) :
    eOpsize .z64 (mkRex false r x b) = ([rexByte true r x b], 1) := by
  cases r <;> cases x <;> cases b <;> decide

/-- The prefixes of a 32-bit instruction. -/
theorem prefix_z32 (r x b : Bool) :
    eOpsize .z32 (mkRex false r x b) =
      (if r || x || b then [rexByte false r x b] else [], 1) := by
  cases r <;> cases x <;> cases b <;> decide

/-! ## The operand -/

/-- `parseIndexed` recovers the operand, with any bytes before and behind it. -/
theorem parseIndexed_indexedTail (pre tail : List (BitVec 8)) (reg scale index base : Nat)
    (hs : scale < 4) (hi : index < 16) (hi4 : index % 8 ≠ 4) (hb : base < 16) (disp : BitVec 64)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    parseIndexed (byteListReader (pre ++ indexedTail reg scale index base disp ++ tail)) pre.length
        (decide (8 ≤ index)) (decide (8 ≤ base)) =
      some ((scale, index), base, disp, (indexedTail reg scale index base disp).length) := by
  have hmod : dispMod base disp < 3 := by unfold dispMod; split_ifs <;> omega
  have hrd : ∀ j, byteListReader (pre ++ indexedTail reg scale index base disp ++ tail)
      (pre.length + j) = byteListReader (indexedTail reg scale index base disp ++ tail) j := by
    intro j
    rw [List.append_assoc, byteListReader_append_ge]
  have h0 : byteListReader (pre ++ indexedTail reg scale index base disp ++ tail) pre.length =
      byte (dispMod base disp * 64 + 8 * (reg % 8) + 4) := hrd 0
  have h1 := hrd 1
  have h1' : byteListReader (indexedTail reg scale index base disp ++ tail) 1 =
    byte (scale * 64 + 8 * (index % 8) + base % 8) := rfl
  rw [h1'] at h1
  have n0 : (byte (dispMod base disp * 64 + 8 * (reg % 8) + 4)).toNat =
      dispMod base disp * 64 + 8 * (reg % 8) + 4 := byte_toNat_of_lt (by omega)
  have n1 : (byte (scale * 64 + 8 * (index % 8) + base % 8)).toNat =
      scale * 64 + 8 * (index % 8) + base % 8 := byte_toNat_of_lt (by omega)
  have a1 : (dispMod base disp * 64 + 8 * (reg % 8) + 4) % 8 = 4 := by omega
  have a2 : (dispMod base disp * 64 + 8 * (reg % 8) + 4) / 64 = dispMod base disp := by omega
  have b1 : (scale * 64 + 8 * (index % 8) + base % 8) / 64 = scale := by omega
  have b2 : (scale * 64 + 8 * (index % 8) + base % 8) / 8 % 8 = index % 8 := by omega
  have b3 : (scale * 64 + 8 * (index % 8) + base % 8) % 8 = base % 8 := by omega
  have c1 : (if decide (8 ≤ index) = true then 8 else 0) + index % 8 = index := by
    by_cases h : 8 ≤ index <;> simp [h] <;> omega
  have c2 : (if decide (8 ≤ base) = true then 8 else 0) + base % 8 = base := by
    by_cases h : 8 ≤ base <;> simp [h] <;> omega
  unfold parseIndexed
  dsimp only
  rw [h0, h1, n0, n1, a1, a2, b1, b2, b3, c1, c2, ite_eq_right (by simp [hi4])]
  by_cases hz : disp = 0 ∧ base % 8 ≠ 5
  · have hm : dispMod base disp = 0 := ite_eq_left hz
    rw [hm, ite_eq_left rfl, ite_eq_right hz.2]
    have ht : dispTail base disp = [] := ite_eq_left hz
    simp only [indexedTail, ht, List.length_cons, List.length_nil, ← hz.1]
  · by_cases h8 : -128 ≤ disp.toInt ∧ disp.toInt ≤ 127
    · have hm : dispMod base disp = 1 := by
        unfold dispMod; rw [ite_eq_right hz, ite_eq_left h8]
      have himm : imm8 (byteListReader (pre ++ indexedTail reg scale index base disp ++ tail))
          (pre.length + 2) = disp := by
        refine imm8_at disp _ _ ?_ h8.1 (by omega)
        rw [hrd 2]
        have ht : dispTail base disp = [byte disp.toNat] := by
          unfold dispTail; rw [ite_eq_right hz, ite_eq_left h8]
        simp only [indexedTail, ht]
        rfl
      rw [hm, ite_eq_right (by decide), ite_eq_left rfl, himm]
      simp only [indexedTail, dispTail, ite_eq_right hz, ite_eq_left h8, List.length_cons,
        List.length_nil]
    · have hm : dispMod base disp = 2 := by
        unfold dispMod; rw [ite_eq_right hz, ite_eq_right h8]
      have himm : imm32 (byteListReader (pre ++ indexedTail reg scale index base disp ++ tail))
          (pre.length + 2) = disp := by
        refine imm32_eImm32_at disp _ _ ?_ hlo hhi
        intro j hj
        rw [Nat.add_assoc, hrd (2 + j)]
        have ht : dispTail base disp = [byte disp.toNat, byte (disp.toNat / 256),
            byte (disp.toNat / 65536), byte (disp.toNat / 16777216)] := by
          unfold dispTail; rw [ite_eq_right hz, ite_eq_right h8]
        simp only [indexedTail, ht]
        interval_cases j
        · exact congrArg byte (by simp)
        · rfl
        · rfl
        · rfl
      rw [hm, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, himm]
      simp only [indexedTail, dispTail, ite_eq_right hz, ite_eq_right h8, List.length_cons,
        List.length_nil]

/-! ## The inverses -/

/-- A successful `decodeAddrForm` is the result of `decodeForm`. -/
theorem decodeForm_of_decodeAddrForm (r : Nat → BitVec 8) (x : X64Insn × Nat)
    (h : decodeAddrForm r = some x) : decodeForm r = some x := by
  unfold decodeForm
  rw [decodeNoRex_of_decodeAddrForm r x h]
  dsimp only
  rw [decodeMemForm_of_decodeAddrForm r x h]
  exact h

theorem rexBits_rexByte (r : Nat → BitVec 8) (w a x b : Bool) (h : r 0 = rexByte w a x b) :
    rexBits r = (1, w, a, x, b) := by
  unfold rexBits
  rw [h]
  cases w <;> cases a <;> cases x <;> cases b <;> decide

theorem rexBits_none (r : Nat → BitVec 8) (n : Nat) (h : r 0 = byte n)
    (hn : n < 256) (hr : n < 0x40 ∨ 0x4F < n) : rexBits r = (0, false, false, false, false) := by
  unfold rexBits
  rw [h, byte_toNat_of_lt hn]
  have : (decide (0x40 ≤ n) && decide (n ≤ 0x4F)) = false := by
    simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [this, Bool.false_eq_true, ite_false]

/-- The register field of ModRM with REX.R. -/
theorem regField (m reg : Nat) (hm : m < 3) (hr : reg < 16) :
    (if decide (8 ≤ reg) = true then 8 else 0) +
      (byte (m * 64 + 8 * (reg % 8) + 4)).toNat / 8 % 8 = reg := by
  rw [byte_toNat_of_lt (by omega)]
  by_cases h : 8 ≤ reg <;> simp [h] <;> omega

/-- `decodeForm` with a REX prefix, an opcode of `addrOpOfOpcode` and an indexed operand. -/
theorem decodeForm_indexed_rex (w : Bool) (opcode reg scale index base : Nat)
    (ho : opcode < 256) (hr : reg < 16) (hs : scale < 4) (hi : index < 16) (hi4 : index % 8 ≠ 4)
    (hb : base < 16) (disp : BitVec 64)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) (op : X64AddrOp)
    (hop : addrOpOfOpcode opcode w reg = some op) (bs : List (BitVec 8))
    (hbs : bs = [rexByte w (decide (8 ≤ reg)) (decide (8 ≤ index)) (decide (8 ≤ base)),
      byte opcode] ++ indexedTail reg scale index base disp) :
    decodeForm (byteListReader bs) = some (.addr op (some (scale, index)) base disp, bs.length) := by
  apply decodeForm_of_decodeAddrForm
  have hp := parseIndexed_indexedTail [rexByte w (decide (8 ≤ reg)) (decide (8 ≤ index))
    (decide (8 ≤ base)), byte opcode] [] reg scale index base hs hi hi4 hb disp hlo hhi
  rw [List.append_nil, ← hbs] at hp
  have hrex := rexBits_rexByte (byteListReader bs) w (decide (8 ≤ reg)) (decide (8 ≤ index))
    (decide (8 ≤ base)) (by rw [hbs]; rfl)
  have h1 : byteListReader bs 1 = byte opcode := by rw [hbs]; rfl
  have h2 : byteListReader bs 2 = byte (dispMod base disp * 64 + 8 * (reg % 8) + 4) := by
    rw [hbs]; rfl
  have hm : dispMod base disp < 3 := by unfold dispMod; split_ifs <;> omega
  unfold decodeAddrForm
  rw [hrex]
  dsimp only
  rw [h1, h2, byte_toNat_of_lt ho, regField _ reg hm hr, hop]
  dsimp only
  rw [show (1 + 1 : Nat) = [rexByte w (decide (8 ≤ reg)) (decide (8 ≤ index)) (decide (8 ≤ base)),
    byte opcode].length from rfl, hp]
  dsimp only
  rw [hbs, List.length_append]

/-- `decodeForm` without a REX prefix. -/
theorem decodeForm_indexed_noRex (opcode reg scale index base : Nat)
    (ho : opcode < 256) (ho' : opcode < 0x40 ∨ 0x4F < opcode) (hr : reg < 8) (hs : scale < 4)
    (hi : index < 8) (hi4 : index % 8 ≠ 4) (hb : base < 8) (disp : BitVec 64)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) (op : X64AddrOp)
    (hop : addrOpOfOpcode opcode false reg = some op) (bs : List (BitVec 8))
    (hbs : bs = [byte opcode] ++ indexedTail reg scale index base disp) :
    decodeForm (byteListReader bs) = some (.addr op (some (scale, index)) base disp, bs.length) := by
  apply decodeForm_of_decodeAddrForm
  have hp := parseIndexed_indexedTail [byte opcode] [] reg scale index base hs (by omega) hi4
    (by omega) disp hlo hhi
  have d1 : decide (8 ≤ index) = false := by simp; omega
  have d2 : decide (8 ≤ base) = false := by simp; omega
  have d3 : decide (8 ≤ reg) = false := by simp; omega
  rw [List.append_nil, ← hbs, d1, d2] at hp
  have h0 : byteListReader bs 0 = byte opcode := by rw [hbs]; rfl
  have hrex := rexBits_none (byteListReader bs) opcode h0 ho ho'
  have h2 : byteListReader bs 1 = byte (dispMod base disp * 64 + 8 * (reg % 8) + 4) := by
    rw [hbs]; rfl
  have hm : dispMod base disp < 3 := by unfold dispMod; split_ifs <;> omega
  have hrf := regField (dispMod base disp) reg hm (by omega)
  rw [d3] at hrf
  unfold decodeAddrForm
  rw [hrex]
  dsimp only
  rw [h0, h2, byte_toNat_of_lt ho, hrf, hop]
  dsimp only
  rw [show (0 + 1 : Nat) = [byte opcode].length from rfl, hp]
  dsimp only
  rw [hbs, List.length_append]

/-- The register of a move or `lea` that is not in the address. -/
def X64AddrOp.reg : X64AddrOp → Nat
  | .load32 r | .store32 r | .lea r => r

/-- The bytes of a form with an index register. -/
theorem encodeInsn_addr_indexed (op : X64AddrOp) (scale index base : Nat) (hr : op.reg < 16)
    (hs : scale < 4) (hi : index < 16) (hb : base < 16) (disp : BitVec 64)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    encodeInsn (.addr op (some (scale, index)) base disp) =
      (match op with
        | .load32 _ | .store32 _ =>
            if 8 ≤ op.reg ∨ 8 ≤ index ∨ 8 ≤ base then
              [rexByte false (decide (8 ≤ op.reg)) (decide (8 ≤ index)) (decide (8 ≤ base))]
            else []
        | _ => [rexByte true (decide (8 ≤ op.reg)) (decide (8 ≤ index)) (decide (8 ≤ base))]) ++
      [byte (match op with
        | .load32 _ => 0x8B
        | .store32 _ => 0x89
        | .lea _ => 0x8D)] ++ indexedTail op.reg scale index base disp := by
  have hcond : ∀ r, ((decide (8 ≤ r) || decide (8 ≤ index) || decide (8 ≤ base)) = true) ↔
      (8 ≤ r ∨ 8 ≤ index ∨ 8 ≤ base) := by
    intro r; simp [or_assoc]
  cases op <;>
    simp only [encodeInsn, X64AddrOp.reg] at hr ⊢ <;>
    simp only [eGenRmReg, eModRM_indexed _ scale index base hr hs hi hb disp hlo hhi, prefix_z64,
      prefix_z32, hcond, List.append_nil, Option.getD_none] <;>
    rfl

/-- `decodeForm` recovers a move or `lea` with an index register. -/
theorem decode_addr_indexed (op : X64AddrOp) (scale index base : Nat) (hr : op.reg < 16)
    (hs : scale < 4) (hi : index < 16) (hi4 : index % 8 ≠ 4) (hb : base < 16) (disp : BitVec 64)
    (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    decodeForm (byteListReader (encodeInsn (.addr op (some (scale, index)) base disp))) =
      some (.addr op (some (scale, index)) base disp,
        (encodeInsn (.addr op (some (scale, index)) base disp)).length) := by
  have he := encodeInsn_addr_indexed op scale index base hr hs hi hb disp hlo hhi
  cases op with
  | lea r =>
      exact decodeForm_indexed_rex true 0x8D r scale index base (by decide) hr hs hi hi4 hb disp
        hlo hhi _ rfl _ he
  | load32 r =>
      by_cases hc : 8 ≤ (X64AddrOp.load32 r).reg ∨ 8 ≤ index ∨ 8 ≤ base
      · simp only [ite_eq_left hc] at he
        exact decodeForm_indexed_rex false 0x8B r scale index base (by decide) hr hs hi hi4 hb
          disp hlo hhi _ rfl _ he
      · simp only [ite_eq_right hc, List.nil_append] at he
        simp only [X64AddrOp.reg] at hc
        exact decodeForm_indexed_noRex 0x8B r scale index base (by decide) (by decide) (by omega) hs
          (by omega) hi4 (by omega) disp hlo hhi _ rfl _ he
  | store32 r =>
      by_cases hc : 8 ≤ (X64AddrOp.store32 r).reg ∨ 8 ≤ index ∨ 8 ≤ base
      · simp only [ite_eq_left hc] at he
        exact decodeForm_indexed_rex false 0x89 r scale index base (by decide) hr hs hi hi4 hb
          disp hlo hhi _ rfl _ he
      · simp only [ite_eq_right hc, List.nil_append] at he
        simp only [X64AddrOp.reg] at hc
        exact decodeForm_indexed_noRex 0x89 r scale index base (by decide) (by decide) (by omega) hs
          (by omega) hi4 (by omega) disp hlo hhi _ rfl _ he

/-- The bytes of `lea reg, [base+disp]`. -/
theorem encodeInsn_lea_base (reg base : Nat) (hr : reg < 16) (hb : base < 16)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    encodeInsn (.addr (.lea reg) none base disp) =
      [byte (72 + (if 8 ≤ reg then 4 else 0) + (if 8 ≤ base then 1 else 0)), byte 0x8D] ++
        memTail reg base disp ++ [] := by
  rw [encodeInsn]
  simp only [eGenRmReg_regBase .z64 reg base hr hb disp hlo hhi [] (byte 0x8D) none]
  simp only [List.append_nil, List.append_assoc]
  rfl

/-- `decodeForm` recovers `lea reg, [base+disp]`. -/
theorem decode_lea_base (reg base : Nat) (hr : reg < 16) (hb : base < 16)
    (disp : BitVec 64) (hlo : -(2^31 : Int) ≤ disp.toInt) (hhi : disp.toInt < 2^31) :
    decodeForm (byteListReader (encodeInsn (.addr (.lea reg) none base disp))) =
      some (.addr (.lea reg) none base disp,
        (encodeInsn (.addr (.lea reg) none base disp)).length) := by
  have hbs := encodeInsn_lea_base reg base hr hb disp hlo hhi
  generalize encodeInsn (.addr (.lea reg) none base disp) = bs at hbs ⊢
  apply decodeForm_of_decodeAddrForm
  obtain ⟨p, hp, hreg, hrm, hlen, -⟩ := parseRM_memTail_rex (byte (72 + (if 8 ≤ reg then 4 else 0) +
    (if 8 ≤ base then 1 else 0))) (byte 0x8D) reg base hb disp hlo hhi []
  rw [← hbs] at hp
  have h1 : byteListReader bs 1 = byte 0x8D := by rw [hbs]; rfl
  have hrex : rexBits (byteListReader bs) =
      (1, true, decide (8 ≤ reg), false, decide (8 ≤ base)) := by
    refine rexBits_rexByte _ _ _ _ _ ?_
    rw [hbs]
    by_cases h1 : 8 ≤ reg <;> by_cases h2 : 8 ≤ base <;>
      simp only [h1, h2, decide_true, decide_false, ite_true, ite_false] <;> rfl
  have hi : parseIndexed (byteListReader bs) 2 false (decide (8 ≤ base)) = none := by
    cases hq : parseIndexed (byteListReader bs) 2 false (decide (8 ≤ base)) with
    | none => rfl
    | some y =>
      rw [parseRM_of_parseIndexed _ 2 false _ _ y hq] at hp
      simp at hp
  have hfield : (byteListReader bs 2).toNat / 8 % 8 = reg % 8 := by
    have h2 : byteListReader bs 2 = byte ((if disp = 0 ∧ base % 8 ≠ 5 then 0
          else if -128 ≤ disp.toInt ∧ disp.toInt ≤ 127 then 64 else 128) +
         8 * (reg % 8) + base % 8) := by rw [hbs]; rfl
    rw [h2]
    split_ifs <;> rw [byte_toNat_of_lt (by omega)] <;> omega
  have hreg' : (if decide (8 ≤ reg) = true then 8 else 0) + reg % 8 = reg := by
    by_cases h : 8 ≤ reg <;> simp [h] <;> omega
  unfold decodeAddrForm
  rw [hrex]
  dsimp only
  rw [h1, hfield, hreg']
  simp only [show (byte 0x8D).toNat = 0x8D from rfl, addrOpOfOpcode, ite_true, hi, hp, hrm,
    baseOfRM, Bool.false_eq_true, ite_false, hlen]
  rw [hbs]
  simp only [List.append_nil, List.length_append]
  rfl

end Flapjack.Compiler.Encoders.X64
