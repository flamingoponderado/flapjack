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

end Flapjack.Compiler.Encoders.AsmProps

namespace Flapjack.Compiler.Encoders.AsmProps

open Flapjack Flapjack.Compiler.Encoders.Asm Flapjack.Compiler.Encoders.AsmSem

theorem instUpd_outside_mem_domain {width : Nat} [NeZero width] (i : HolInst width)
    (s : AsmState width) (x : BitVec width)
    (h : ¬ s.memDomain x ∧ ¬ (instUpd i s).failed) :
    (instUpd i s).mem x = s.mem x := by
  obtain ⟨hdom, hok⟩ := h
  cases i with
  | skip => rfl
  | const r imm => rfl
  | arith a =>
    simp only [instUpd, arithUpd]
    rfl
  | mem m r a => exact memOp_outside_mem_domain m r a s x ⟨hdom, hok⟩
  | fp f =>
    simp only [instUpd, fpUpd]
    rfl

end Flapjack.Compiler.Encoders.AsmProps
