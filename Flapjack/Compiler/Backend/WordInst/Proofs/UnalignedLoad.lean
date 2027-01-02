module

public import Flapjack.Compiler.Backend.WordInst
public import Flapjack.Compiler.Backend.Semantics.WordSem.Inst

@[expose] public section

/-!
# The two-word form of an unaligned load: semantics

`unalignedLoad_value`: where `unalignedHigh q | unalignedLow q` has a value, it is the value
of a `loadU` at the address `q`. Flapjack extension, no HOL counterpart.
-/

namespace Flapjack.Compiler.Backend.WordInst

open Flapjack WordSemStateFiniteExact Flapjack.Compiler.Encoders.Asm

/-- A bit of the word with the given bytes. -/
theorem getLsbD_leWordOfBytes {width : Nat} (bs : List (BitVec 8)) (j : Nat) (hj : j < width) :
    (leWordOfBytes bs : BitVec width).getLsbD j = (bs.getD (j / 8) 0).getLsbD (j % 8) := by
  induction bs generalizing j with
  | nil => simp [leWordOfBytes]
  | cons b bs ih =>
    simp only [leWordOfBytes, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
      hj, decide_true, Bool.true_and]
    by_cases h : j < 8
    · simp [h, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
    · rw [ih (j - 8) (by omega), BitVec.getLsbD_of_ge b j (by omega)]
      have h1 : j / 8 = (j - 8) / 8 + 1 := by omega
      have h2 : (j - 8) % 8 = j % 8 := by omega
      simp [h, h1, h2]

theorem byteAlign64_toNat (x : BitVec 64) :
    (riscvByteAlignHOL x).toNat = x.toNat / 8 * 8 := by
  have hx := x.isLt
  have hb : Nat.log2 (64 / 8) = 3 := by decide
  simp only [riscvByteAlignHOL, hb, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  omega

theorem getLsbD_neg8 (j : Nat) (hj : j < 64) :
    (-8 : BitVec 64).getLsbD j = decide (3 ≤ j) := by
  have : ∀ j < 64, (-8 : BitVec 64).getLsbD j = decide (3 ≤ j) := by decide
  exact this j hj

theorem and_neg8_toNat (a : BitVec 64) : (a &&& (-8 : BitVec 64)).toNat = a.toNat / 8 * 8 := by
  have : a &&& (-8 : BitVec 64) = riscvByteAlignHOL a := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hb : Nat.log2 (64 / 8) = 3 := by decide
    rw [BitVec.getLsbD_and, getLsbD_neg8 j hj]
    simp only [riscvByteAlignHOL, hb, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, hj,
      decide_true, Bool.true_and]
    by_cases h : j < 3
    · simp only [h, decide_true, Bool.not_true, Bool.false_and, show ¬ 3 ≤ j by omega,
        decide_false, Bool.and_false]
    · simp only [h, decide_false, Bool.not_false, Bool.true_and, show 3 ≤ j by omega,
        decide_true, Bool.and_true, show 3 + (j - 3) = j by omega]
  rw [this, byteAlign64_toNat]

/-- One byte of the eight: it lies in the word of `a` or in the next one. -/
theorem loadByte_two_words (m : BitVec 64 → WordLocW 64) (d : BitVec 64 → Bool)
    (a w0 w1 : BitVec 64) (h0 : m (a &&& (-8 : BitVec 64)) = .word w0) (d0 : d (a &&& (-8 : BitVec 64)) = true)
    (h1 : m ((a &&& (-8 : BitVec 64)) + 8) = .word w1) (d1 : d ((a &&& (-8 : BitVec 64)) + 8) = true)
    (i : Nat) (hi : i < 8) :
    memLoadByteAuxExact m d false (a + BitVec.ofNat 64 i) =
      some (if a.toNat % 8 + i < 8 then (w0 >>> (8 * (a.toNat % 8 + i))).setWidth 8
        else (w1 >>> (8 * (a.toNat % 8 + i - 8))).setWidth 8) := by
  have ha := a.isLt
  have hn : (a + BitVec.ofNat 64 i).toNat = (a.toNat + i) % 2 ^ 64 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  by_cases h : a.toNat % 8 + i < 8
  · have hal : riscvByteAlignHOL (a + BitVec.ofNat 64 i) = a &&& (-8 : BitVec 64) := by
      apply BitVec.eq_of_toNat_eq
      rw [byteAlign64_toNat, and_neg8_toNat, hn]; omega
    have hk : (a.toNat + i) % 2 ^ 64 % (64 / 8) = a.toNat % 8 + i := by omega
    simp only [memLoadByteAuxExact, hal, h0, d0, ite_true, h, getByteHOL8, byteIndexHOL,
      Bool.false_eq_true, ite_false, hn, hk]
  · have hal : riscvByteAlignHOL (a + BitVec.ofNat 64 i) = (a &&& (-8 : BitVec 64)) + 8 := by
      apply BitVec.eq_of_toNat_eq
      rw [byteAlign64_toNat, hn, BitVec.toNat_add (a &&& (-8 : BitVec 64)) 8, and_neg8_toNat,
        show (8 : BitVec 64).toNat = 8 from rfl]
      omega
    have hk : (a.toNat + i) % 2 ^ 64 % (64 / 8) = a.toNat % 8 + i - 8 := by omega
    simp only [memLoadByteAuxExact, hal, h1, d1, ite_true, h, getByteHOL8, byteIndexHOL,
      Bool.false_eq_true, ite_false, hn, hk]

theorem readBytearray_of_bytes (f : BitVec 64 → Option (BitVec 8)) (g : Nat → BitVec 8) (n : Nat) :
    ∀ (a : BitVec 64) (k : Nat), (∀ i < n, f (a + BitVec.ofNat 64 (k + i)) = some (g (k + i))) →
      readBytearrayWordHOL (a + BitVec.ofNat 64 k) n f =
        some ((List.range n).map fun i => g (k + i)) := by
  induction n with
  | zero => intro a k _; rfl
  | succ n ih =>
    intro a k h
    have e : a + BitVec.ofNat 64 k + 1 = a + BitVec.ofNat 64 (k + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]; rfl
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    have ht := ih a (k + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show k + (i + 1) = k + 1 + i by omega] at this)
    simp only [readBytearrayWordHOL, h0, e, ht, Option.bind_eq_bind, Option.bind_some,
      Option.pure_def, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
    congr 2
    apply List.map_congr_left
    intro i _
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [show k + 1 + i = k + (i + 1) by omega]

/-- The two words that hold the eight bytes, shifted together, are the eight bytes. -/
theorem loadU_two_words (m : BitVec 64 → WordLocW 64) (d : BitVec 64 → Bool)
    (a w0 w1 : BitVec 64) (h0 : m (a &&& (-8 : BitVec 64)) = .word w0) (d0 : d (a &&& (-8 : BitVec 64)) = true)
    (h1 : m ((a &&& (-8 : BitVec 64)) + 8) = .word w1) (d1 : d ((a &&& (-8 : BitVec 64)) + 8) = true) :
    memLoadUExact m d a = some (((w1 <<< (1 : Nat)) <<< (63 - 8 * (a.toNat % 8))) |||
      (w0 >>> (8 * (a.toNat % 8)))) := by
  have hr := readBytearray_of_bytes (memLoadByteAuxExact m d false) _ 8 a 0
    (fun i hi => by rw [Nat.zero_add]; exact loadByte_two_words m d a w0 w1 h0 d0 h1 d1 i hi)
  rw [show a + BitVec.ofNat 64 0 = a by simp] at hr
  simp only [memLoadUExact, show 64 / 8 = 8 from rfl, hr, Option.map_some, Option.some.injEq,
    Nat.zero_add]
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_leWordOfBytes _ j hj]
  have hs : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize a.toNat % 8 = s at hs
  have hj8 : j / 8 < 8 := by omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj8]
  simp only [Option.map_some, Option.getD_some, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
  by_cases h : s + j / 8 < 8
  · have e : 8 * (s + j / 8) + j % 8 = 8 * s + j := by omega
    simp only [h, ite_true, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, e,
      show j % 8 < 8 by omega, decide_true, Bool.true_and]
    by_cases h' : j < 63 - 8 * s
    · simp [h']
    · simp [h', show j - (63 - 8 * s) = 0 by omega]
  · have e : 8 * (s + j / 8 - 8) + j % 8 = j - (63 - 8 * s) - 1 := by omega
    simp only [h, ite_false, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, e,
      show j % 8 < 8 by omega, decide_true, Bool.true_and,
      show ¬ j < 63 - 8 * s by omega, show ¬ j - (63 - 8 * s) < 1 by omega,
      show j - (63 - 8 * s) < 64 by omega, decide_false, Bool.not_false,
      BitVec.getLsbD_of_ge w0 (8 * s + j) (by omega), Bool.or_false]

/-- The value of a binary operation on two words. -/
theorem wordExp_op2_word {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) (op : BinOp) (e1 e2 : WordLangExpHOL (BitVec width))
    {w1 w2 : BitVec width} (h1 : wordExp s e1 = some (.word w1))
    (h2 : wordExp s e2 = some (.word w2)) :
    wordExp s (.op op [e1, e2]) = (wordOpHOL op [w1, w2]).map WordLocW.word := by
  rw [wordExp]
  simp [h1, h2, theWords]

theorem wordExp_shift_some {width : Nat} [NeZero width] {C F : Type}
    {s : WordSemStateFiniteExact width C F} {sh : Shift} {e1 e2 : WordLangExpHOL (BitVec width)}
    {v : BitVec width} (h : wordExp s (.shift sh e1 e2) = some (.word v)) :
    ∃ w w1, wordExp s e1 = some (.word w) ∧ wordExp s e2 = some (.word w1) ∧
      wordShiftHOL sh w w1.toNat = some v := by
  rw [wordExp] at h
  split at h
  · rename_i w w1 h1 h2
    obtain ⟨x, hx, hxv⟩ := Option.map_eq_some_iff.1 h
    cases hxv
    exact ⟨w, w1, h1, h2, hx⟩
  · cases h

theorem wordExp_load_some {width : Nat} [NeZero width] {C F : Type}
    {s : WordSemStateFiniteExact width C F} {e : WordLangExpHOL (BitVec width)}
    {v : BitVec width} (h : wordExp s (.load e) = some (.word v)) :
    ∃ a, wordExp s e = some (.word a) ∧ s.mdomain a = true ∧ s.memory a = .word v := by
  rw [wordExp] at h
  split at h
  · rename_i a h1
    unfold memLoad at h
    split at h
    · rename_i hd
      exact ⟨a, h1, hd, Option.some.inj h⟩
    · cases h
  · cases h

/-- Only words can be operands. -/
theorem wordExp_op2_some {width : Nat} [NeZero width] {C F : Type}
    {s : WordSemStateFiniteExact width C F} {op : BinOp} {e1 e2 : WordLangExpHOL (BitVec width)}
    {v : WordLocW width} (h : wordExp s (.op op [e1, e2]) = some v) :
    ∃ w1 w2, wordExp s e1 = some (.word w1) ∧ wordExp s e2 = some (.word w2) := by
  rw [wordExp] at h
  cases h1 : wordExp s e1 with
  | none => simp [h1, theWords] at h
  | some x1 =>
    cases h2 : wordExp s e2 with
    | none => cases x1 <;> simp [h1, h2, theWords] at h
    | some x2 =>
      cases x1 with
      | loc _ _ => simp [h1, h2, theWords] at h
      | word w1 =>
        cases x2 with
        | loc _ _ => simp [h1, h2, theWords] at h
        | word w2 => exact ⟨w1, w2, rfl, rfl⟩

/-- Where the two-word form has a value, `q` is an address and the value is the word there. -/
theorem unalignedLoad_value {C F : Type} (s : WordSemStateFiniteExact 64 C F)
    (q : WordLangExpHOL (BitVec 64)) (x1 x2 : BitVec 64)
    (hh : wordExp s (unalignedHigh q) = some (.word x1))
    (hl : wordExp s (unalignedLow q) = some (.word x2)) :
    ∃ a, wordExp s q = some (.word a) ∧ memLoadUExact s.memory s.mdomain a = some (x1 ||| x2) := by
  have hc : ∀ v : BitVec 64, wordExp s (.const v) = some (.word v) := fun v => by rw [wordExp]
  rw [unalignedLow] at hl
  rw [unalignedHigh] at hh
  obtain ⟨w0, n0, hl0, hn0, hlv⟩ := wordExp_shift_some hl
  obtain ⟨al, hal, d0, h0⟩ := wordExp_load_some hl0
  obtain ⟨a, _, hq, -⟩ := wordExp_op2_some hal
  refine ⟨a, hq, ?_⟩
  have hand : ∀ v : BitVec 64, wordExp s (.op .and [q, .const v]) = some (.word (a &&& v)) := by
    intro v
    rw [wordExp_op2_word s _ _ _ hq (hc v)]
    have : a &&& (v &&& ~~~(0 : BitVec 64)) = a &&& v := by
      have h1 : ~~~(0 : BitVec 64) = BitVec.allOnes 64 := by decide
      rw [h1, BitVec.and_allOnes]
    exact congrArg (fun x => some (WordLocW.word x)) this
  have h7 : (a &&& (7 : BitVec 64)).toNat = a.toNat % 8 := by
    rw [BitVec.toNat_and, show (7 : BitVec 64).toNat = 2 ^ 3 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have ha8 : a.toNat % 8 < 8 := Nat.mod_lt _ (by decide)
  have hsh : ∀ n : BitVec 64, wordExp s (.shift .lsl (.op .and [q, .const 7]) (.const 3)) =
      some (.word n) → n.toNat = 8 * (a.toNat % 8) := by
    intro n hn
    obtain ⟨w, w1, hw, hw1, hv⟩ := wordExp_shift_some hn
    rw [hand] at hw; rw [hc] at hw1
    cases hw; cases hw1
    have h3 : (3 : BitVec 64).toNat = 3 := rfl
    rw [h3] at hv
    simp only [wordShiftHOL, show ¬ (3 ≠ 0 ∧ 64 ≤ 3) by decide, ite_false, Option.some.injEq] at hv
    rw [← hv, BitVec.toNat_shiftLeft, h7, Nat.shiftLeft_eq]; omega
  rw [hand] at hal
  cases hal
  have hn0' := hsh n0 hn0
  simp only [wordShiftHOL, hn0', show ¬ (8 * (a.toNat % 8) ≠ 0 ∧ 64 ≤ 8 * (a.toNat % 8)) by omega,
    ite_false, Option.some.injEq] at hlv
  -- the high part
  obtain ⟨y, n1, hy, hn1, hhv⟩ := wordExp_shift_some hh
  obtain ⟨w1, one, hy1, hone, hyv⟩ := wordExp_shift_some hy
  rw [hc] at hone
  cases hone
  obtain ⟨ah, hah, d1, h1⟩ := wordExp_load_some hy1
  have hadd : wordExp s (.op .add [.op .and [q, .const (-8)], .const 8]) =
      some (.word ((a &&& (-8 : BitVec 64)) + (8 + 0))) := by
    rw [wordExp_op2_word s _ _ _ (hand _) (hc 8)]; rfl
  rw [hadd, show (8 : BitVec 64) + 0 = 8 from rfl] at hah
  cases hah
  obtain ⟨n2, _, hn2, -⟩ := wordExp_op2_some hn1
  have hx : wordExp s (.op .xor [.shift .lsl (.op .and [q, .const 7]) (.const 3), .const 63]) =
      some (.word (n2 ^^^ (63 ^^^ 0))) := by
    rw [wordExp_op2_word s _ _ _ hn2 (hc 63)]; rfl
  rw [hx] at hn1
  cases hn1
  have hxn : (n2 ^^^ ((63 : BitVec 64) ^^^ 0)).toNat = 63 - 8 * (a.toNat % 8) := by
    rw [BitVec.toNat_xor, hsh n2 hn2, show ((63 : BitVec 64) ^^^ 0).toNat = 63 from rfl]
    have : ∀ k < 8, 8 * k ^^^ 63 = 63 - 8 * k := by decide
    exact this _ ha8
  have h11 : (1 : BitVec 64).toNat = 1 := rfl
  rw [h11] at hyv
  rw [hxn] at hhv
  simp only [wordShiftHOL, show ¬ (1 ≠ 0 ∧ 64 ≤ 1) by decide, ite_false, Option.some.injEq] at hyv
  simp only [wordShiftHOL, show ¬ (63 - 8 * (a.toNat % 8) ≠ 0 ∧ 64 ≤ 63 - 8 * (a.toNat % 8)) by omega,
    ite_false, Option.some.injEq] at hhv
  rw [loadU_two_words s.memory s.mdomain a w0 w1 h0 d0 h1 d1, ← hhv, ← hyv, ← hlv]

theorem instSelectExp_unaligned {width : Nat} [NeZero width] {c : AsmConfigExact width} {op : BinOp}
    {e1 e2 q : WordLangExpHOL (BitVec width)} {w : BitVec width} (tar temp : Nat)
    (h : unalignedLoad? c op e1 e2 = some (q, w)) :
    instSelectExp c tar temp (.op op [e1, e2]) =
      .seq (instSelectExp c temp temp q) (.inst (.mem .loadU tar (.addr temp w))) := by
  rw [instSelectExp]
  split
  · rename_i h'
    rw [h] at h'; cases h'; rfl
  · rename_i h'
    rw [h] at h'; cases h'

/-- The original clause of a binary operation. -/
theorem instSelectExp_op2 {width : Nat} [NeZero width] {c : AsmConfigExact width} {op : BinOp}
    {e1 e2 : WordLangExpHOL (BitVec width)} (tar temp : Nat) :
    unalignedLoad? c op e1 e2 = none →
    instSelectExp c tar temp (.op op [e1, e2]) =
      if isLookupCurrHeap e2 then
        .seq (instSelectExp c temp temp e1) (.opCurrHeap op tar temp)
      else if isLookupCurrHeap e1 ∧ op ≠ .sub then
        .seq (instSelectExp c temp temp e2) (.opCurrHeap op tar temp)
      else
        match e2 with
        | .const w =>
            if c.validImm (.inl op) w then
              .seq (instSelectExp c temp temp e1) (.inst (.arith (.binop op tar temp (.imm w))))
            else if op = .add ∧ c.validImm (.inl .sub) (-w) then
              .seq (instSelectExp c temp temp e1) (.inst (.arith (.binop .sub tar temp (.imm (-w)))))
            else
              .seq (instSelectExp c temp temp e1) (.seq (.inst (.const (temp + 1) w))
                (.inst (.arith (.binop op tar temp (.reg (temp + 1))))))
        | _ => .seq (instSelectExp c temp temp e1) (.seq (instSelectExp c (temp + 1) (temp + 1) e2)
            (.inst (.arith (.binop op tar temp (.reg (temp + 1)))))) := by
  intro h
  rw [instSelectExp]
  split
  · rename_i h'
    rw [h] at h'; cases h'
  · split
    · rfl
    · split
      · rfl
      · cases e2 <;> rfl

/-- The two-word form evaluates to the word at the address that was recognised. -/
theorem unalignedLoad?_value {width : Nat} [NeZero width] {C F : Type}
    (s : WordSemStateFiniteExact width C F) {c : AsmConfigExact width} {op : BinOp}
    {e1 e2 q : WordLangExpHOL (BitVec width)} {w v : BitVec width}
    (h : unalignedLoad? c op e1 e2 = some (q, w))
    (he : wordExp s (.op op [e1, e2]) = some (.word v)) :
    ∃ a, wordExp s q = some (.word a) ∧ memLoadUExact s.memory s.mdomain (a + w) = some v := by
  obtain ⟨-, -, rfl, rfl, q0, rfl, rfl, hq⟩ := unalignedLoad?_spec h
  obtain ⟨x1, x2, h1, h2⟩ := wordExp_op2_some he
  rw [wordExp_op2_word s _ _ _ h1 h2] at he
  have hv : x1 ||| (x2 ||| 0) = v := by
    have : (Option.map WordLocW.word (wordOpHOL .or [x1, x2]) : Option (WordLocW 64)) =
      some (.word (x1 ||| (x2 ||| 0))) := rfl
    rw [this] at he; cases he; rfl
  have hz : x2 ||| (0 : BitVec 64) = x2 := by simp
  rw [hz] at hv
  obtain ⟨a, ha, hload⟩ := unalignedLoad_value s q0 x1 x2 h1 h2
  rw [hv] at hload
  rcases hq with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
  · obtain ⟨b, w', hb, hw'⟩ := wordExp_op2_some ha
    rw [wordExp_op2_word s _ _ _ hb hw'] at ha
    rw [wordExp] at hw'
    cases hw'
    refine ⟨b, hb, ?_⟩
    have : (Option.map WordLocW.word (wordOpHOL .add [b, w]) : Option (WordLocW 64)) =
      some (.word (b + (w + 0))) := rfl
    rw [this] at ha; cases ha
    have hz : w + (0 : BitVec 64) = w := by simp
    rwa [hz] at hload
  · refine ⟨a, ha, ?_⟩
    have hz : a + (0 : BitVec 64) = a := by simp
    rwa [hz]

end Flapjack.Compiler.Backend.WordInst
