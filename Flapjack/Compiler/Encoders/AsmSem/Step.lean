module

public import Flapjack.Compiler.Encoders.AsmSem.MemOps
public import Flapjack.Compiler.Encoders.AsmSem.FpUpdates
public import Flapjack.Misc.BytesInMemory

@[expose] public section

/-!
# asmSem instruction and assembly transitions

Ports of `inst_def`, `jump_to_offset_def`, `asm_def` and `asm_step_def`
(`asmSemScript.sml:225-258`) over the reviewed `upd_reg`, `arith_upd`, `mem_op`, `fp_upd`,
`upd_pc`, `read_reg`, `reg_imm`, `assert`, `word_cmp`, `aligned`, `bytes_in_memory`, `asm_ok`
and `asm_config` ports. HOL `~s2.failed` is `¬ s2.failed`, `asm_ok i c` is `asmOkExact i c`,
and the `link_reg` case's `T` is `True`.
-/

namespace Flapjack.Compiler.Encoders.AsmSem
open Flapjack Flapjack.Compiler.Encoders.Asm

/-- Exact HOL `inst_def` (`asmSemScript.sml:225-231`): the five instruction clauses. -/
@[hol "cakeml/compiler/encoders/asm/asmSemScript.sml" "inst_def" (words_as_type_indexed_bitvec)]
noncomputable def instUpd {width : Nat} [NeZero width] :
    HolInst width → AsmState width → AsmState width
  | .skip, s => s
  | .const r imm, s => updReg r imm s
  | .arith x, s => arithUpd x s
  | .mem m r a, s => memOp m r a s
  | .fp fp, s => fpUpd fp s

/-- Exact HOL `jump_to_offset_def` (`asmSemScript.sml:233-235`). -/
@[hol "cakeml/compiler/encoders/asm/asmSemScript.sml" "jump_to_offset_def"
  (words_as_type_indexed_bitvec)]
def jumpToOffset {width : Nat} [NeZero width] (w : BitVec width) (s : AsmState width) :
    AsmState width :=
  updPc (s.pc + w) s

/-- What a load puts into a register, with the checks of the load in the state. No register
changes. -/
noncomputable def loadValue {width : Nat} [NeZero width] (operator : HolMemop) (base : Nat)
    (offset : Int) (s : AsmState width) : BitVec width × AsmState width :=
  let next := memOp operator base (.addr base (BitVec.ofInt width offset)) s
  (readReg base next, { s with failed := next.failed })

/-- The two sides of a comparison with memory. -/
noncomputable def memCompareValues {width : Nat} [NeZero width] (operands : MemCompare)
    (s : AsmState width) : (BitVec width × BitVec width) × AsmState width :=
  match operands with
  | .byteImm base offset value =>
      let next := loadValue .load8 base offset s
      ((next.1, BitVec.ofNat width value), next.2)
  | .memReg base offset register =>
      let next := loadValue .load base offset s
      ((next.1, readReg register s), next.2)
  | .regMem register base offset =>
      let next := loadValue .load base offset s
      ((readReg register s, next.1), next.2)

/-- `memStore` of a word with a value that is not in a register. -/
noncomputable def storeValue {width : Nat} [NeZero width] (value : BitVec width) (base : Nat)
    (offset : Int) (s : AsmState width) : AsmState width :=
  let a := readReg base s + BitVec.ofInt width offset
  let next := writeMemWord (valueWidth := width)
    (if s.be then a + BitVec.ofNat width (width / 8 - 1) else a) (width / 8) value s
  assertState (holAligned (holLOG2 (width / 8)) a) next

/-- What is added to the base register. -/
def displacement {width : Nat} [NeZero width] (address : AsmAddress) (s : AsmState width) :
    BitVec width :=
  match address.index with
  | some (scale, register) => readReg register s <<< scale + BitVec.ofInt width address.offset
  | none => BitVec.ofInt width address.offset

noncomputable def extUpd {width : Nat} [NeZero width] :
    AsmExt → AsmState width → AsmState width
  | .storeImm base offset value, s => storeValue (BitVec.ofInt width value) base offset s
  | .address operation address, s =>
      instUpd (operation.inst address.base (displacement address s)) s

/-- HOL `asm_def` (`asmSemScript.sml:237-248`): the six assembly clauses, and two for the
instructions that HOL does not have. -/
@[hol "cakeml/compiler/encoders/asm/asmSemScript.sml" "asm_def" (words_as_type_indexed_bitvec)]
noncomputable def asmUpd {width : Nat} [NeZero width] :
    HolAsm width → BitVec width → AsmState width → AsmState width
  | .inst i, pc, s => updPc pc (instUpd i s)
  | .jump l, _, s => jumpToOffset l s
  | .jumpCmp cmp r ri l, pc, s =>
      if wordCmpHOL cmp (readReg r s) (regImm ri s) then jumpToOffset l s else updPc pc s
  | .call l, pc, s => jumpToOffset l (updReg s.lr pc s)
  | .jumpReg r, _, s =>
      let a := readReg r s
      updPc a (assertState (holAligned s.align a) s)
  | .loc r l, pc, s => updPc pc (updReg r (s.pc + l) s)
  | .jumpCmpMem cmp operands l, pc, s =>
      let ((a, b), next) := memCompareValues operands s
      if wordCmpHOL cmp a b then jumpToOffset l next else updPc pc next
  | .ext e, pc, s => updPc pc (extUpd e s)

/-- Exact HOL `asm_step_def` (`asmSemScript.sml:250-258`): the seven conjuncts in order. -/
@[hol "cakeml/compiler/encoders/asm/asmSemScript.sml" "asm_step_def" (words_as_type_indexed_bitvec)]
noncomputable def asmStep {width : Nat} [NeZero width] (c : AsmConfigExact width)
    (s1 : AsmState width) (i : HolAsm width) (s2 : AsmState width) : Prop :=
  bytesInMemoryHOL s1.pc (c.encode i) s1.mem s1.memDomain ∧
    (match c.linkReg with
     | some r => s1.lr = r
     | none => True) ∧
    s1.be = c.bigEndian ∧
    s1.align = c.codeAlignment ∧
    asmUpd i (s1.pc + BitVec.ofNat width (c.encode i).length) s1 = s2 ∧
    ¬ s2.failed ∧
    asmOkExact i c = true

end Flapjack.Compiler.Encoders.AsmSem
