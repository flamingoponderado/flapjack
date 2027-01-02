module

public import Flapjack.Compiler.Backend.LabSem.Inst
public import Flapjack.Compiler.Backend.Semantics.WordSem.Accessors

@[expose] public section

/-!
# labLang semantics of the instructions with an operand in memory

Flapjack extension, no HOL counterpart (`Compiler/Encoders/AsmMem.lean`).
-/

namespace Flapjack.Compiler.Backend.LabSem

open Flapjack.Compiler.Encoders.Asm

variable {width : Nat} [NeZero width] {C F : Type}

/-- What a load would put into a register, `none` if the load fails. -/
noncomputable def loadValue (operator : HolMemop) (base : Nat) (offset : Int)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) : Option (WordLocW width) :=
  let next := asmInst (.mem operator base (.addr base (BitVec.ofInt width offset))) state
  if next.failed then none else some (next.regs base)

/-- The result of a comparison with memory, `none` if it is not defined. -/
noncomputable def memCompare (comparison : HolCmp) (operands : MemCompare)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) : Option Bool :=
  match operands with
  | .byteImm base offset value =>
      match loadValue .load8 base offset state with
      | some left => wordSemWordCmp comparison left (.word (BitVec.ofNat width value))
      | none => none
  | .memReg base offset register =>
      match loadValue .load base offset state with
      | some left => wordSemWordCmp comparison left (state.regs register)
      | none => none
  | .regMem register base offset =>
      match loadValue .load base offset state with
      | some right => wordSemWordCmp comparison (state.regs register) right
      | none => none

/-- `memStore` of a value that is not in a register. -/
def storeValue (value : WordLocW width) (address : HolAddr width)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) :
    Flapjack.Compiler.Backend.LabSem.State width C F :=
  match addrValue address state with
  | none => assertState false state
  | some target =>
      assertState (decide (target.toNat % (width / 8) = 0) && state.memDomain target)
        (updMem target value state)

/-- What is added to the base register, `none` if the index is not a word. -/
def displacement (address : AsmAddress)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) : Option (BitVec width) :=
  match address.index with
  | some (scale, register) =>
      match state.regs register with
      | .word value => some (value <<< scale + BitVec.ofInt width address.offset)
      | .loc _ _ => none
  | none => some (BitVec.ofInt width address.offset)

/-- The instruction that HOL has, with an offset that is computed. -/
noncomputable def asmAddress (operation : AddressOp) (address : AsmAddress)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) :
    Flapjack.Compiler.Backend.LabSem.State width C F :=
  match displacement address state with
  | some value => asmInst (operation.inst address.base value) state
  | none => assertState false state

noncomputable def asmExt (instruction : AsmExt)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) :
    Flapjack.Compiler.Backend.LabSem.State width C F :=
  match instruction with
  | .storeImm base offset value =>
      storeValue (.word (BitVec.ofInt width value)) (.addr base (BitVec.ofInt width offset)) state
  | .address operation address => asmAddress operation address state

theorem asmExtConsts (instruction : AsmExt)
    (state : Flapjack.Compiler.Backend.LabSem.State width C F) :
    (asmExt instruction state).pc = state.pc ∧
    (asmExt instruction state).code = state.code ∧
    (asmExt instruction state).clock = state.clock ∧
    (asmExt instruction state).ffi = state.ffi := by
  cases instruction with
  | storeImm =>
    simp only [asmExt, storeValue]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | address operation address =>
    simp only [asmExt, asmAddress]
    split
    · have h := asmInstConsts (operation.inst address.base ‹_›) state
      exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    · exact ⟨rfl, rfl, rfl, rfl⟩

end Flapjack.Compiler.Backend.LabSem
