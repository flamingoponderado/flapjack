module

public import Flapjack.Compiler.Backend.LabAddr
public import Flapjack.Compiler.Backend.LabFuse.Proofs.Straight

@[expose] public section

/-!
# The value of a postponed computation

`exprOf_value`: the expression has the value that the instruction puts into its register.
`memLine_runs` and `exprLine_runs`: what the instructions do that use an expression.
-/

namespace Flapjack.Compiler.Backend.LabAddr

open Flapjack.Compiler.Backend.LabLang Flapjack.Compiler.Backend.LabSem
open Flapjack.Compiler.Backend.LabFuse
open Flapjack.Compiler.Encoders.Asm Flapjack

variable {width : Nat} [NeZero width] {C F : Type}

/-! ## Values -/

def wordOf : WordLocW width → Option (BitVec width)
  | .word value => some value
  | .loc _ _ => none

def baseValue (regs : Nat → WordLocW width) : Option Nat → Option (BitVec width)
  | some register => wordOf (regs register)
  | none => some 0#width

def indexValue (regs : Nat → WordLocW width) : Option (Nat × Nat) → Option (BitVec width)
  | some (scale, register) => (wordOf (regs register)).map fun value : BitVec width => value <<< scale
  | none => some 0#width

def Address.value (regs : Nat → WordLocW width) (address : Address width) : Option (BitVec width) :=
  match baseValue regs address.base, indexValue regs address.index with
  | some base, some index => some (base + index + address.offset)
  | _, _ => none

def Expr.value (regs : Nat → WordLocW width) : Expr width → Option (WordLocW width)
  | .copy register => some (regs register)
  | .number address => (address.value regs).map .word

theorem wordOf_eq {value : WordLocW width} {word : BitVec width} (h : wordOf value = some word) :
    value = .word word := by
  cases value with
  | word => exact congrArg WordLocW.word (Option.some.inj h)
  | loc => simp [wordOf] at h

theorem Address.value_eq {regs : Nat → WordLocW width} {address : Address width} {word : BitVec width}
    (h : address.value regs = some word) : ∃ base index, baseValue regs address.base = some base ∧
      indexValue regs address.index = some index ∧ base + index + address.offset = word := by
  unfold Address.value at h
  split at h
  · rename_i base index h1 h2
    exact ⟨base, index, h1, h2, Option.some.inj h⟩
  · simp at h

theorem Expr.toAddress_value {regs : Nat → WordLocW width} {expr : Expr width} {word : BitVec width}
    (h : expr.value regs = some (.word word)) : expr.toAddress.value regs = some word := by
  cases expr with
  | copy register =>
    have h : regs register = .word word := Option.some.inj h
    simp [Expr.toAddress, Address.value, baseValue, indexValue, h, wordOf]
  | number address =>
    simp only [Expr.value, Option.map_eq_some_iff] at h
    obtain ⟨word', h1, h2⟩ := h
    rw [Expr.toAddress, h1]
    exact congrArg some (WordLocW.word.inj h2)

theorem Address.plus_value {regs : Nat → WordLocW width} {address : Address width}
    {word : BitVec width} (h : address.value regs = some word) (offset : BitVec width) :
    (address.plus offset).value regs = some (word + offset) := by
  obtain ⟨base, index, h1, h2, rfl⟩ := Address.value_eq h
  simp only [Address.plus, Address.value, h1, h2, BitVec.add_assoc]

theorem Address.shift_value {regs : Nat → WordLocW width} {address shifted : Address width}
    {word : BitVec width} {count : Nat} (h : address.value regs = some word)
    (hs : address.shift count = some shifted) : shifted.value regs = some (word <<< count) := by
  obtain ⟨base, index, h1, h2, rfl⟩ := Address.value_eq h
  rcases address with ⟨b, i, offset⟩
  simp only at h1 h2
  unfold Address.shift at hs
  split at hs
  · rename_i register e1 e2
    simp only at e1 e2
    subst e1 e2
    split at hs
    · obtain rfl := Option.some.inj hs
      obtain rfl := Option.some.inj h2
      have h1 : wordOf (regs register) = some base := h1
      simp [Address.value, baseValue, indexValue, h1, BitVec.shiftLeft_add_distrib]
    · simp at hs
  · rename_i scale register e1 e2
    simp only at e1 e2
    subst e1 e2
    split at hs
    · obtain rfl := Option.some.inj hs
      obtain rfl := Option.some.inj h1
      simp only [indexValue, Option.map_eq_some_iff] at h2
      obtain ⟨value, h2, rfl⟩ := h2
      simp [Address.value, baseValue, indexValue, h2, BitVec.shiftLeft_add_distrib, BitVec.shiftLeft_add]
    · simp at hs
  · simp at hs

theorem Address.add_value {regs : Nat → WordLocW width} {left right sum : Address width}
    {l r : BitVec width} (hl : left.value regs = some l) (hr : right.value regs = some r)
    (hs : left.add right = some sum) : sum.value regs = some (l + r) := by
  obtain ⟨b1, i1, h1, h2, rfl⟩ := Address.value_eq hl
  obtain ⟨b2, i2, h3, h4, rfl⟩ := Address.value_eq hr
  rcases left with ⟨lb, li, lo⟩
  rcases right with ⟨rb, ri, ro⟩
  simp only at h1 h2 h3 h4
  have ac : ∀ a b c d : BitVec width, a + b + (c + d) = a + c + (b + d) := by
    intro a b c d; ac_rfl
  unfold Address.add at hs
  split at hs
  · rename_i x y e1 e2 e3 e4
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    obtain rfl := Option.some.inj h2
    obtain rfl := Option.some.inj h4
    have h1 : wordOf (regs x) = some b1 := h1
    have h3 : wordOf (regs y) = some b2 := h3
    split at hs <;> obtain rfl := Option.some.inj hs
    · simp only [Address.value, baseValue, indexValue, h1, h3, Option.map_some, BitVec.add_zero,
        BitVec.shiftLeft_zero, Option.some.injEq]
      rw [BitVec.add_comm b2 b1]
      exact (ac b1 lo b2 ro).symm
    · simp only [Address.value, baseValue, indexValue, h1, h3, Option.map_some, BitVec.add_zero,
        BitVec.shiftLeft_zero, Option.some.injEq]
      exact (ac b1 lo b2 ro).symm
  · rename_i x index e1 e2 e3 e4
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    obtain rfl := Option.some.inj h2
    obtain rfl := Option.some.inj h3
    obtain rfl := Option.some.inj hs
    simp only [Address.value, h1, h4, BitVec.add_zero, BitVec.zero_add, Option.some.injEq]
    exact (ac b1 lo i2 ro).symm
  · rename_i index y e1 e2 e3 e4
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h4
    obtain rfl := Option.some.inj hs
    simp only [Address.value, h2, h3, BitVec.add_zero, BitVec.zero_add, Option.some.injEq]
    rw [BitVec.add_comm b2 i1]
    exact (ac i1 lo b2 ro).symm
  · simp at hs

/-- Registers that an expression does not use can change. -/
theorem Expr.value_congr {regs regs' : Nat → WordLocW width} {expr : Expr width}
    (h : ∀ register, expr.uses register = true → regs register = regs' register) :
    expr.value regs = expr.value regs' := by
  cases expr with
  | copy register => simp only [Expr.value, h register (by simp [Expr.uses])]
  | number address =>
    rcases address with ⟨base, index, offset⟩
    have h1 : baseValue regs base = baseValue regs' base := by
      cases base with
      | none => rfl
      | some register =>
        simp only [baseValue, h register (by simp [Expr.uses, Address.uses])]
    have h2 : indexValue regs index = indexValue regs' index := by
      rcases index with _ | ⟨scale, register⟩
      · rfl
      · simp only [indexValue, h register (by simp [Expr.uses, Address.uses])]
    simp only [Expr.value, Address.value, h1, h2]

/-! ## The instruction that computes an expression -/

theorem copy_value (register source : Nat) (s : LabSem.State width C F) :
    asmInst (.arith (.binop .or register source (.reg source))) s =
      updReg register (s.regs source) s := by
  cases h : s.regs source <;> simp [asmInst, arithUpd, regImm, h, binopUpd]

theorem exprOf_value {operand : Nat → Option (Expr width)} {instruction : HolInst width}
    {register : Nat} {expr : Expr width} (h : exprOf operand instruction = some (register, expr))
    (s : LabSem.State width C F) {regs : Nat → WordLocW width}
    (ho : ∀ x e, operand x = some e → e.value regs = some (s.regs x))
    (hf : (asmInst instruction s).failed = false) :
    ∃ value, asmInst instruction s = updReg register value s ∧ expr.value regs = some value := by
  have toWord : ∀ {x e word}, operand x = some e → s.regs x = .word word →
      e.toAddress.value regs = some word :=
    fun h1 h2 => Expr.toAddress_value ((ho _ _ h1).trans (congrArg some h2))
  unfold exprOf at h
  split at h
  · -- a copy
    rename_i r1 r2 r3
    split at h
    · rename_i heq
      subst heq
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨e, h1, rfl, rfl⟩ := h
      exact ⟨s.regs r2, copy_value r1 r2 s, ho _ _ h1⟩
    · simp at h
  · -- `+ value`
    rename_i r1 r2 value
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e, h1, rfl, rfl⟩ := h
    cases h2 : s.regs r2 with
    | loc => simp [asmInst, arithUpd, regImm, h2, assertState] at hf
    | word word =>
      refine ⟨.word (word + value), ?_, ?_⟩
      · simp [asmInst, arithUpd, regImm, h2, binopUpd]
      · simp only [Expr.value, Address.plus_value (toWord h1 h2), Option.map_some]
  · -- `- value`
    rename_i r1 r2 value
    simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e, h1, rfl, rfl⟩ := h
    cases h2 : s.regs r2 with
    | loc => simp [asmInst, arithUpd, regImm, h2, assertState] at hf
    | word word =>
      refine ⟨.word (word - value), ?_, ?_⟩
      · simp [asmInst, arithUpd, regImm, h2, binopUpd]
      · simp only [Expr.value, Address.plus_value (toWord h1 h2), Option.map_some, BitVec.sub_eq_add_neg]
  · -- a sum
    rename_i r1 r2 r3
    split at h
    · rename_i left right h1 h1'
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨sum, hsum, rfl, rfl⟩ := h
      cases h2 : s.regs r2 with
      | loc => simp [asmInst, arithUpd, regImm, h2, assertState] at hf
      | word word =>
        cases h3 : s.regs r3 with
        | loc => simp [asmInst, arithUpd, regImm, h2, h3, assertState] at hf
        | word word' =>
          refine ⟨.word (word + word'), ?_, ?_⟩
          · simp [asmInst, arithUpd, regImm, h2, h3, binopUpd]
          · simp only [Expr.value, Address.add_value (toWord h1 h2) (toWord h1' h3) hsum,
              Option.map_some]
    · simp at h
  · -- a shift
    rename_i r1 r2 value
    split at h
    · rename_i e h1
      simp only [Option.map_eq_some_iff, Prod.mk.injEq] at h
      obtain ⟨shifted, hs, rfl, rfl⟩ := h
      cases h2 : s.regs r2 with
      | loc => simp [asmInst, arithUpd, regImm, h2, assertState] at hf
      | word word =>
        by_cases hlt : value.toNat < width
        · refine ⟨.word (word <<< value.toNat), ?_, ?_⟩
          · have hk : (!decide (value.toNat < width) || s.failed) = s.failed := by simp [hlt]
            simp only [asmInst, arithUpd, regImm, h2, assertState, updReg, hk]
            rfl
          · simp only [Expr.value, Address.shift_value (toWord h1 h2) hs, Option.map_some]
        · simp [asmInst, arithUpd, regImm, h2, hlt, assertState] at hf
    · simp at h
  · simp at h

/-! ## The instructions that use an expression -/

theorem displacement_value {base : Nat} {index : Option (Nat × Nat)} {offset word : BitVec width}
    {s : LabSem.State width C F}
    (h : Address.value s.regs ⟨some base, index, offset⟩ = some word) :
    ∃ value, displacement ⟨base, index, offset.toInt⟩ s = some value ∧
      addrValue (.addr base value) s = some word := by
  obtain ⟨b, i, h1, h2, rfl⟩ := Address.value_eq h
  have h1 := wordOf_eq h1
  refine ⟨i + offset, ?_, by simp only [addrValue, h1, BitVec.add_assoc]⟩
  rcases index with _ | ⟨scale, register⟩
  · obtain rfl := Option.some.inj h2
    simp [displacement]
  · simp only [indexValue, Option.map_eq_some_iff] at h2
    obtain ⟨value, h2, rfl⟩ := h2
    simp [displacement, wordOf_eq h2]

/-- The line of `memLine` does what the load or store does at an address with the same value. -/
theorem memLine_runs {config : AsmConfigExact width} {operator : HolMemop} {register : Nat}
    {address : Address width} {bytes : List (BitVec 8)} {len : Nat} {line : CodeLine width}
    (h : memLine config operator register address bytes len = some line)
    (s : LabSem.State width C F) {word : BitVec width} (hv : address.value s.regs = some word) :
    ∃ f : LabSem.State width C F → LabSem.State width C F, Straight f line ∧
      ∃ base value, f s = asmInst (.mem operator register (.addr base value)) s ∧
        addrValue (.addr base value) s = some word := by
  rcases address with ⟨base, index, offset⟩
  unfold memLine at h
  split at h
  · rename_i base' e1 e2
    simp only at e1 e2
    subst e1 e2
    split at h
    · obtain rfl := Option.some.inj h
      obtain ⟨b, i, h1, h2, rfl⟩ := Address.value_eq hv
      obtain rfl := Option.some.inj h2
      exact ⟨_, straight_inst _ _ _, base', offset, rfl, by
        simp only [addrValue, wordOf_eq h1, BitVec.add_zero]⟩
    · simp at h
  · rename_i base' index' e1 e2
    simp only at e1 e2
    subst e1 e2
    obtain ⟨value, hd, ha⟩ := displacement_value hv
    split at h
    · rename_i operation ho
      simp only at h
      split at h
      · obtain rfl := Option.some.inj h
        refine ⟨_, straight_ext _ _ _, base', value, ?_, ha⟩
        simp only [asmExt, asmAddress, hd]
        cases operator <;> simp only [AddressOp.ofMemop, Option.some.injEq, reduceCtorEq] at ho <;>
          subst ho <;> rfl
      · simp at h
    · simp at h
  · simp at h

theorem exprLine_runs {config : AsmConfigExact width} {register : Nat} {expr : Expr width}
    {bytes : List (BitVec 8)} {len : Nat} {line : CodeLine width}
    (h : exprLine config register expr bytes len = some line) (s : LabSem.State width C F)
    {value : WordLocW width} (hv : expr.value s.regs = some value) :
    ∃ f : LabSem.State width C F → LabSem.State width C F, Straight f line ∧
      f s = updReg register value s := by
  unfold exprLine at h
  split at h
  · rename_i source
    simp only at h
    split at h
    · obtain rfl := Option.some.inj h
      obtain rfl := Option.some.inj hv
      exact ⟨_, straight_inst _ _ _, copy_value register source s⟩
    · simp at h
  · rename_i base index offset
    simp only at h
    split at h
    · obtain rfl := Option.some.inj h
      simp only [Expr.value, Option.map_eq_some_iff] at hv
      obtain ⟨word, hv, rfl⟩ := hv
      obtain ⟨d, hd, ha⟩ := displacement_value hv
      refine ⟨_, straight_ext _ _ _, ?_⟩
      simp only [asmExt, asmAddress, hd, AddressOp.inst, asmInst, arithUpd]
      obtain ⟨b, i, h1, -, -⟩ := Address.value_eq hv
      have h1 := wordOf_eq h1
      simp only [addrValue, h1, Option.some.injEq] at ha
      simp [regImm, h1, binopUpd, ha]
    · simp at h
  · simp at h

theorem assertState_of_ok {condition : Bool} {s s' : LabSem.State width C F}
    (h : (assertState condition s).failed = false) :
    assertState condition s = s ∧ assertState condition s' = s' := by
  have hc : condition = true := by
    cases condition with
    | true => rfl
    | false => simp [assertState] at h
  subst hc
  simp [assertState]

/-- A load or store at the same address, with other registers. -/
theorem mem_same {operator : HolMemop} {register source base base' : Nat}
    {offset offset' : BitVec width} (s : LabSem.State width C F) (r' : Nat → WordLocW width)
    (ha : addrValue (.addr base' offset') (withRegs r' s) = addrValue (.addr base offset) s)
    (hl : asmIsLoad operator = true → source = register)
    (hs : asmIsLoad operator = false → r' source = s.regs register)
    (hf : (asmInst (.mem operator register (.addr base offset)) s).failed = false) :
    (asmIsLoad operator = true ∧ ∃ value,
      asmInst (.mem operator register (.addr base offset)) s = updReg register value s ∧
      asmInst (.mem operator source (.addr base' offset')) (withRegs r' s) =
        updReg register value (withRegs r' s)) ∨
    (asmIsLoad operator = false ∧
      (asmInst (.mem operator register (.addr base offset)) s).regs = s.regs ∧
      asmInst (.mem operator source (.addr base' offset')) (withRegs r' s) =
        withRegs r' (asmInst (.mem operator register (.addr base offset)) s)) := by
  have mem1 : (withRegs r' s).memory = s.memory := rfl
  have mem2 : (withRegs r' s).memDomain = s.memDomain := rfl
  have mem3 : (withRegs r' s).be = s.be := rfl
  cases operator with
  | load | load8 | load32 | loadU =>
    obtain rfl := hl rfl
    refine .inl ⟨rfl, ?_⟩
    simp only [asmInst, memOp, memLoad, memLoadByte, memLoad32, memLoadU, ha, mem1, mem2, mem3]
      at hf ⊢
    repeat' first
      | exact ⟨_, rfl, rfl⟩
      | exact ⟨_, (assertState_of_ok (s' := s) hf).1, (assertState_of_ok hf).2⟩
      | (simp [assertState] at hf; done)
      | split at hf
  | store | store8 | store32 =>
    have hr : (withRegs r' s).regs source = s.regs register := hs rfl
    refine .inr ⟨rfl, ?_⟩
    simp only [asmInst, memOp, memStore, memStoreByte, memStore32, ha, hr, mem1, mem2, mem3]
      at hf ⊢
    repeat' first
      | exact ⟨rfl, rfl⟩
      | (simp [assertState] at hf; done)
      | split at hf
  | load16 | store16 => simp [asmInst, memOp, assertState] at hf

end Flapjack.Compiler.Backend.LabAddr
