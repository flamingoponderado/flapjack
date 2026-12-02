import Flapjack

namespace Flapjack.Compiler.Encoders.AsmProps

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.AsmSem

theorem memLoad_mem {width : Nat} [NeZero width] (n r : Nat) (a : HolAddr width)
    (s : AsmState width) : (memLoad n r a s).mem = s.mem := by
  simp only [memLoad, updReg, assertState_mem]
  exact readMemWord_mem_eq_direct _ _ _

theorem memStore_mem {width : Nat} [NeZero width] (n r : Nat) (a : HolAddr width)
    (s : AsmState width) (x : BitVec width)
    (hok : ¬ (memStore n r a s).failed) (hdom : ¬ s.memDomain x) :
    (memStore n r a s).mem x = s.mem x := by
  simp only [memStore, assertState_mem]
  obtain ⟨_, hf⟩ := not_failed_assertState hok
  exact writeMemWord_mem_eq _ _ _ _ x (by simp [hf]) hdom

theorem arithUpd_mem {width : Nat} [NeZero width] (a : HolArith width) (s : AsmState width)
    (x : BitVec width) : (arithUpd a s).mem x = s.mem x := by
  cases a with
  | binop op d src ri => simp [arithUpd, binopUpd, updReg]
  | shift op d src ri => simp [arithUpd, updReg, assertState]
  | div d p q => simp [arithUpd, updReg, assertState]
  | longMul dl dr sl sr => simp [arithUpd, updReg]
  | longDiv dl dr sl sr q => simp [arithUpd, updReg, assertState]
  | addCarry d c sl sr => simp [arithUpd, updReg]
  | addOverflow d c sl sr => simp [arithUpd, updReg]
  | subOverflow d c sl sr => simp [arithUpd, updReg]

theorem fpUpd_mem {width : Nat} [NeZero width] (f : HolFp) (s : AsmState width)
    (x : BitVec width) : (fpUpd f s).mem x = s.mem x := by
  cases f with
  | fpLess d l r => simp [fpUpd, updReg]
  | fpLessEqual d l r => simp [fpUpd, updReg]
  | fpEqual d l r => simp [fpUpd, updReg]
  | fpAbs d src => simp [fpUpd, updFpReg]
  | fpNeg d src => simp [fpUpd, updFpReg]
  | fpSqrt d src => simp [fpUpd, updFpReg]
  | fpAdd d l r => simp [fpUpd, updFpReg]
  | fpSub d l r => simp [fpUpd, updFpReg]
  | fpMul d l r => simp [fpUpd, updFpReg]
  | fpDiv d l r => simp [fpUpd, updFpReg]
  | fpFma d l r => simp [fpUpd, updFpReg]
  | fpMov d src => simp [fpUpd, updFpReg]
  | fpMovToReg d1 d2 src =>
    simp only [fpUpd]
    split
    · simp [updReg]
    · simp [updReg]
  | fpMovFromReg d src1 src2 => simp [fpUpd, updFpReg]
  | fpToInt d src =>
    simp only [fpUpd]
    split
    · simp [assertState]
    · simp only [updFpReg, assertState]
      split
      · simp
      · simp
  | fpFromInt d src => simp [fpUpd, updFpReg]

@[hol "cakeml/compiler/encoders/asm/asmPropsScript.sml" "mem_op_outside_mem_domain"
  (words_as_type_indexed_bitvec)]
theorem memOp_outside_mem_domain {width : Nat} [NeZero width] (m : HolMemop) (n : Nat)
    (a : HolAddr width) (s : AsmState width) (x : BitVec width)
    (h : ¬ s.memDomain x ∧ ¬ (memOp m n a s).failed) :
    (memOp m n a s).mem x = s.mem x := by
  obtain ⟨hdom, hok⟩ := h
  cases m with
  | load =>
    simp only [memOp] at hok ⊢
    rw [memLoad_mem]
  | store =>
    simp only [memOp] at hok ⊢
    exact memStore_mem _ _ _ _ x hok hdom
  | load8 =>
    simp only [memOp] at hok ⊢
    rw [memLoad_mem]
  | store8 =>
    simp only [memOp] at hok ⊢
    exact memStore_mem _ _ _ _ x hok hdom
  | load16 =>
    simp only [memOp] at hok ⊢
    rw [memLoad_mem]
  | store16 =>
    simp only [memOp] at hok ⊢
    exact memStore_mem _ _ _ _ x hok hdom
  | load32 =>
    simp only [memOp] at hok ⊢
    rw [memLoad_mem]
  | store32 =>
    simp only [memOp] at hok ⊢
    exact memStore_mem _ _ _ _ x hok hdom

@[hol "cakeml/compiler/encoders/asm/asmPropsScript.sml" "inst_outside_mem_domain"
  (words_as_type_indexed_bitvec)]
theorem instUpd_outside_mem_domain {width : Nat} [NeZero width] (i : HolInst width)
    (s : AsmState width) (x : BitVec width)
    (h : ¬ s.memDomain x ∧ ¬ (instUpd i s).failed) :
    (instUpd i s).mem x = s.mem x := by
  obtain ⟨hdom, hok⟩ := h
  cases i with
  | skip => rfl
  | const r imm => rfl
  | arith a =>
    simp only [instUpd]
    exact arithUpd_mem a s x
  | mem m r a =>
    simp only [instUpd]
    exact memOp_outside_mem_domain m r a s x ⟨hdom, hok⟩
  | fp f =>
    simp only [instUpd]
    exact fpUpd_mem f s x

@[hol "cakeml/compiler/encoders/asm/asmPropsScript.sml" "asm_outside_mem_domain"
  (words_as_type_indexed_bitvec)]
theorem asmUpd_outside_mem_domain {width : Nat} [NeZero width] (i : HolAsm width)
    (p : BitVec width) (s : AsmState width) (x : BitVec width)
    (h : ¬ s.memDomain x ∧ ¬ (asmUpd i p s).failed) :
    (asmUpd i p s).mem x = s.mem x := by
  obtain ⟨hdom, hok⟩ := h
  cases i with
  | inst ins =>
    simp only [asmUpd, updPc] at hok ⊢
    exact instUpd_outside_mem_domain ins s x ⟨hdom, hok⟩
  | jump l =>
    simp [asmUpd, jumpToOffset, updPc]
  | jumpCmp cmp r ri l =>
    simp only [asmUpd]
    split
    · simp [jumpToOffset, updPc]
    · simp [updPc]
  | call l =>
    simp [asmUpd, jumpToOffset, updReg, updPc]
  | jumpReg r =>
    simp [asmUpd, updPc, assertState]
  | loc r l =>
    simp [asmUpd, updPc, updReg]

@[hol "cakeml/compiler/encoders/asm/asmPropsScript.sml" "asm_step_outside_mem_domain"
  (words_as_type_indexed_bitvec)]
theorem asmStep_outside_mem_domain {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (s1 s2 : AsmState width) (i : HolAsm width) (h : asmStep c s1 i s2)
    (x : BitVec width) (hdom : ¬ s1.memDomain x) :
    s2.mem x = s1.mem x := by
  obtain ⟨_, _, _, _, hupd, hfail, _⟩ := h
  rw [← hupd] at hfail ⊢
  exact asmUpd_outside_mem_domain i _ s1 x ⟨hdom, hfail⟩

end Flapjack.Compiler.Encoders.AsmProps
