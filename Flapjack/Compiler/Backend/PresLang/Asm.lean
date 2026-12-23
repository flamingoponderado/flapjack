module

public import Flapjack.Compiler.Backend.PresLang.Source
public import Flapjack.Compiler.Encoders.Asm

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Assembly display shared by the WordLang, StackLang and LabLang explorer
printers. The definitions follow the `asm_*_to_display_def` group in
`cakeml/compiler/backend/presLangScript.sml`. HOL's `sExp` payloads are
`mlstring` while the display tree uses Lean `String`, so each tagged definition
carries the empty-list `names_as_string` form (no named binder carries the
payload) with a `holMlStringWitness_<decl>` establishing `DisplayExprRanged`.
The word-carrying definitions remain untagged while the word representation is
under review. -/
namespace Flapjack.Compiler.Backend.PresLang.Asm
open Flapjack.Compiler.Encoders.Asm

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def numbers (name : String) (ns : List Nat) : DisplayExpr := item name (ns.map number)

/-- Byte-range of a printed number: the ASCII decimal digits. -/
private theorem number_ranged (n : Nat) : DisplayExprRanged (number n) := by
  simp only [number, DisplayExprRanged]
  exact Flapjack.Pancake.PanLang.nameRanged_toString n

/-- Byte-range of a named item whose children are printed numbers. -/
private theorem numbers_ranged (name : String)
    (h : Flapjack.Pancake.PanLang.NameRanged name) (ns : List Nat) :
    DisplayExprRanged (numbers name ns) := by
  simp only [numbers, item, DisplayExprRanged]
  refine ⟨h, ?_⟩
  intro child hc
  rw [List.mem_map] at hc
  obtain ⟨n, -, rfl⟩ := hc
  exact number_ranged n

def binop : BinOp → DisplayExpr
  | .add => .string "Add" | .sub => .string "Sub" | .and => .string "And"
  | .or => .string "Or" | .xor => .string "Xor"

/-- HOL `asm_binop_to_display_def` (`presLangScript.sml:994`): the binary
    operator as a named item. The labels are anonymous `mlstring` literals, so
    the qualifier uses empty lists; `holMlStringWitness_asmBinopToDisplay`
    proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_binop_to_display_def" 994
  (names_as_string := []) (names_as_string_boundary := [])]
def asmBinopToDisplay : BinOp → DisplayExpr := binop

/-- Byte-range witness for `asmBinopToDisplay`: the five ASCII labels. -/
theorem holMlStringWitness_asmBinopToDisplay (op : BinOp) :
    DisplayExprRanged (asmBinopToDisplay op) := by
  cases op
  all_goals simp only [asmBinopToDisplay, binop, DisplayExprRanged]
  all_goals decide

def comparison : Cmp → DisplayExpr
  | .equal => .string "Equal" | .lower => .string "Lower" | .less => .string "Less"
  | .test => .string "Test" | .notEqual => .string "NotEqual" | .notLower => .string "NotLower"
  | .notLess => .string "NotLess" | .notTest => .string "NotTest"

/-- HOL `asm_cmp_to_display_def` (`presLangScript.sml:1045`): the comparison as
    a named item, with anonymous `mlstring` labels (empty-list qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_cmp_to_display_def" 1045
  (names_as_string := []) (names_as_string_boundary := [])]
def asmCmpToDisplay : Cmp → DisplayExpr := comparison

/-- Byte-range witness for `asmCmpToDisplay`: the eight ASCII labels. -/
theorem holMlStringWitness_asmCmpToDisplay (op : Cmp) :
    DisplayExprRanged (asmCmpToDisplay op) := by
  cases op
  all_goals simp only [asmCmpToDisplay, comparison, DisplayExprRanged]
  all_goals decide

def memoryOp : WordMemOp → DisplayExpr
  | .load => .string "Load" | .load8 => .string "Load8" | .load16 => .string "Load16"
  | .load32 => .string "Load32" | .store => .string "Store" | .store8 => .string "Store8"
  | .store16 => .string "Store16" | .store32 => .string "Store32"

def regImm [CakeDisplayWord α] : WordRegImm α → DisplayExpr
  | .reg n => item "Reg" [number n]
  | .imm w => itemWithWord "Imm" w

def address [CakeDisplayWord α] : WordLangAddr α → DisplayExpr
  | .addr n w => item "Addr" [number n, wordToDisplay w]

def arithmetic [CakeDisplayWord α] : WordLangArith α → DisplayExpr
  | .binop op d s r => item "Binop" [binop op, number d, number s, regImm r]
  | .shift op d s r => item "Shift" [Source.shift op, number d, number s, regImm r]
  | .div a b c => numbers "Div" [a,b,c]
  | .longMul a b c d => numbers "LongMul" [a,b,c,d]

  | .longDiv a b c d e => numbers "LongDiv" [a,b,c,d,e]
  | .addCarry a b c d => numbers "AddCarry" [a,b,c,d]
  | .addOverflow a b c d => numbers "AddOverflow" [a,b,c,d]
  | .subOverflow a b c d => numbers "SubOverflow" [a,b,c,d]

/-- Original `asm_reg_imm_to_display_def` (`presLangScript.sml:1003`): a
    register or immediate operand, `Reg` with a printed register or `Imm` with
    the byte-rangeable word rendering.  `α` carries the reviewed
    `CakeDisplayWord` rendering and the labels are anonymous `mlstring`s. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_reg_imm_to_display_def" 1003
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def asmRegImmToDisplay [CakeDisplayWord α] : WordRegImm α → DisplayExpr :=
  regImm

/-- Byte-range witness for `asmRegImmToDisplay`. -/
theorem holMlStringWitness_asmRegImmToDisplay {α : Type u_1} [CakeDisplayWord α]
    (r : WordRegImm α) : DisplayExprRanged (asmRegImmToDisplay r) := by
  cases r with
  | reg n =>
    simp only [asmRegImmToDisplay, regImm, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact number_ranged n
  | imm w =>
    simp only [asmRegImmToDisplay, regImm, itemWithWord, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_wordToDisplay w

/-- The reviewed `CakeDisplayWord` instance used by `asmRegImmToDisplay`. -/
theorem holCakeDisplayWordWitness_asmRegImmToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Original `asm_addr_to_display_def` (`presLangScript.sml:1027`): an address
    as a register plus a word. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_addr_to_display_def" 1027
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def asmAddrToDisplay [CakeDisplayWord α] : WordLangAddr α → DisplayExpr :=
  address

/-- Byte-range witness for `asmAddrToDisplay`. -/
theorem holMlStringWitness_asmAddrToDisplay {α : Type u_1} [CakeDisplayWord α]
    (a : WordLangAddr α) : DisplayExprRanged (asmAddrToDisplay a) := by
  cases a with
  | addr n w =>
    simp only [asmAddrToDisplay, address, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged n
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_wordToDisplay w

/-- The reviewed `CakeDisplayWord` instance used by `asmAddrToDisplay`. -/
theorem holCakeDisplayWordWitness_asmAddrToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Original `asm_arith_to_display_def` (`presLangScript.sml:1009`): an
    arithmetic operation. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_arith_to_display_def" 1009
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def asmArithToDisplay [CakeDisplayWord α] : WordLangArith α → DisplayExpr :=
  arithmetic

/-- Byte-range witness for `asmArithToDisplay`. -/
theorem holMlStringWitness_asmArithToDisplay {α : Type u_1} [CakeDisplayWord α]
    (a : WordLangArith α) : DisplayExprRanged (asmArithToDisplay a) := by
  cases a with
  | binop op d s r =>
    simp only [asmArithToDisplay, arithmetic, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact holMlStringWitness_asmBinopToDisplay op
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged d
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged s
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_asmRegImmToDisplay r
  | shift op d s r =>
    simp only [asmArithToDisplay, arithmetic, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Source.holMlStringWitness_shiftToDisplay op
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged d
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged s
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_asmRegImmToDisplay r
  | div a b c =>
    simp only [asmArithToDisplay, arithmetic]
    exact numbers_ranged "Div" (by decide) [a, b, c]
  | longMul a b c d =>
    simp only [asmArithToDisplay, arithmetic]
    exact numbers_ranged "LongMul" (by decide) [a, b, c, d]
  | longDiv a b c d e =>
    simp only [asmArithToDisplay, arithmetic]
    exact numbers_ranged "LongDiv" (by decide) [a, b, c, d, e]
  | addCarry a b c d =>
    simp only [asmArithToDisplay, arithmetic]
    exact numbers_ranged "AddCarry" (by decide) [a, b, c, d]
  | addOverflow a b c d =>
    simp only [asmArithToDisplay, arithmetic]
    exact numbers_ranged "AddOverflow" (by decide) [a, b, c, d]
  | subOverflow a b c d =>
    simp only [asmArithToDisplay, arithmetic]
    exact numbers_ranged "SubOverflow" (by decide) [a, b, c, d]

/-- The reviewed `CakeDisplayWord` instance used by `asmArithToDisplay`. -/
theorem holCakeDisplayWordWitness_asmArithToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- HOL `asm_memop_to_display_def` (`presLangScript.sml:1033`): a memory
    operation, with anonymous `mlstring` labels (empty-list qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_memop_to_display_def" 1033
  (names_as_string := []) (names_as_string_boundary := [])]
def asmMemOpToDisplay : WordMemOp → DisplayExpr := memoryOp

/-- Byte-range witness for `asmMemOpToDisplay`: the eight ASCII labels. -/
theorem holMlStringWitness_asmMemOpToDisplay (op : WordMemOp) :
    DisplayExprRanged (asmMemOpToDisplay op) := by
  cases op
  all_goals simp only [asmMemOpToDisplay, memoryOp, DisplayExprRanged]
  all_goals decide

def floatingPoint : WordLangFp → DisplayExpr
  | .fpLess a b c => numbers "FPLess" [a,b,c]
  | .fpLessEqual a b c => numbers "FPLessEqual" [a,b,c]
  | .fpEqual a b c => numbers "FPEqual" [a,b,c]
  | .fpAbs a b => numbers "FPAbs" [a,b] | .fpNeg a b => numbers "FPNeg" [a,b]
  | .fpSqrt a b => numbers "FPSqrt" [a,b] | .fpAdd a b c => numbers "FPAdd" [a,b,c]
  | .fpSub a b c => numbers "FPSub" [a,b,c] | .fpMul a b c => numbers "FPMul" [a,b,c]
  | .fpDiv a b c => numbers "FPDiv" [a,b,c] | .fpFma a b c => numbers "FPFma" [a,b,c]
  | .fpMov a b => numbers "FPMov" [a,b] | .fpMovToReg a b c => numbers "FPMovToReg" [a,b,c]
  | .fpMovFromReg a b c => numbers "FPMovFromReg" [a,b,c]
  | .fpToInt a b => numbers "FPToInt" [a,b] | .fpFromInt a b => numbers "FPFromInt" [a,b]

/-- HOL `asm_fp_to_display_def` (`presLangScript.sml:1057`): the FP instruction
    as a named item with numbered operands. The item names are anonymous
    `mlstring` literals (empty-list qualifier) and the children are decimal
    `num` payloads; `holMlStringWitness_asmFpToDisplay` proves the tree
    byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_fp_to_display_def" 1057
  (names_as_string := []) (names_as_string_boundary := [])]
def asmFpToDisplay : WordLangFp → DisplayExpr := floatingPoint

/-- Byte-range witness for `asmFpToDisplay`: ASCII item names with printed
    number children. -/
theorem holMlStringWitness_asmFpToDisplay (op : WordLangFp) :
    DisplayExprRanged (asmFpToDisplay op) := by
  cases op
  all_goals simp only [asmFpToDisplay, floatingPoint]
  all_goals exact numbers_ranged _ (by decide) _

def instruction [CakeDisplayWord α] : WordLangInst α → DisplayExpr
  | .skip => .string "Skip"
  | .const n w => item "Const" [number n, wordToDisplay w]
  | .arith a => item "Arith" [arithmetic a]
  | .mem op n addr => item "Mem" [memoryOp op, number n, address addr]
  | .fp f => item "FP" [floatingPoint f]

/-- Original `asm_inst_to_display_def` (`presLangScript.sml:1077`): the machine
    instruction. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_inst_to_display_def" 1077
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def asmInstToDisplay [CakeDisplayWord α] : WordLangInst α → DisplayExpr :=
  instruction

/-- Byte-range witness for `asmInstToDisplay`. -/
theorem holMlStringWitness_asmInstToDisplay {α : Type u_1} [CakeDisplayWord α]
    (i : WordLangInst α) : DisplayExprRanged (asmInstToDisplay i) := by
  cases i with
  | skip =>
    simp only [asmInstToDisplay, instruction, DisplayExprRanged]
    decide
  | const n w =>
    simp only [asmInstToDisplay, instruction, item, DisplayExprRanged]
    exact Source.rangedItem₂ (by decide) (number_ranged n)
      (holMlStringWitness_wordToDisplay w)
  | arith a =>
    simp only [asmInstToDisplay, instruction, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (holMlStringWitness_asmArithToDisplay a)
  | mem op n addr =>
    simp only [asmInstToDisplay, instruction, item, DisplayExprRanged]
    exact Source.rangedItem₃ (by decide) (holMlStringWitness_asmMemOpToDisplay op)
      (number_ranged n) (holMlStringWitness_asmAddrToDisplay addr)
  | fp f =>
    simp only [asmInstToDisplay, instruction, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (holMlStringWitness_asmFpToDisplay f)

/-- The reviewed `CakeDisplayWord` instance used by `asmInstToDisplay`. -/
theorem holCakeDisplayWordWitness_asmInstToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- The original spells the jump-register constructor `JumpReg>`. -/
def assembly {width : Nat} : AsmData width → DisplayExpr
  | .inst i => instruction i
  | .jump w => itemWithWord "Jump" w
  | .jumpCmp c n r w => item "JumpCmp" [comparison c, number n, regImm r, wordToDisplay w]
  | .call w => itemWithWord "Call" w
  | .jumpReg n => item "JumpReg>" [number n]
  | .loc n w => item "Loc" [number n, wordToDisplay w]

/-- HOL `asm_asm_to_display_def` (`presLangScript.sml:1088`): the encoded
    assembly datum, including jumps, calls and location references, over the
    exact `HolAsm` carrier. The labels are anonymous `mlstring` literals and the
    word payloads use the reviewed `BitVec width` rendering, so the declaration
    carries the empty `names_as_string` form together with
    `words_as_type_indexed_bitvec`. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "asm_asm_to_display_def" 1088
  (names_as_string := []) (names_as_string_boundary := []) (words_as_type_indexed_bitvec)]
def asmAsmToDisplay {width : Nat} [NeZero width] : HolAsm width → DisplayExpr
  | .inst i => instruction i.toWordLangInst
  | .jump w => itemWithWord "Jump" w
  | .jumpCmp c n r w =>
      item "JumpCmp" [comparison c, number n, regImm r.toWordRegImm, wordToDisplay w]
  | .call w => itemWithWord "Call" w
  | .jumpReg n => item "JumpReg>" [number n]
  | .loc n w => item "Loc" [number n, wordToDisplay w]

/-- Byte-range witness for `asmAsmToDisplay`: every label, register, number and
word payload is byte-rangeable. -/
theorem holMlStringWitness_asmAsmToDisplay {width : Nat} [NeZero width]
    (inst : HolAsm width) : DisplayExprRanged (asmAsmToDisplay inst) := by
  cases inst with
  | inst i =>
      simp only [asmAsmToDisplay]
      exact holMlStringWitness_asmInstToDisplay i.toWordLangInst
  | jump w =>
      simp only [asmAsmToDisplay]
      exact holMlStringWitness_itemWithWord "Jump" w (by decide)
  | jumpCmp c n r w =>
      simp only [asmAsmToDisplay, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact holMlStringWitness_asmCmpToDisplay c
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact holMlStringWitness_asmRegImmToDisplay r.toWordRegImm
          · rw [List.mem_singleton] at hc
            rw [hc]
            exact holMlStringWitness_wordToDisplay w
  | call w =>
      simp only [asmAsmToDisplay]
      exact holMlStringWitness_itemWithWord "Call" w (by decide)
  | jumpReg n =>
      simp only [asmAsmToDisplay, item, DisplayExprRanged]
      exact Source.rangedItem₁ (by decide) (number_ranged n)
  | loc n w =>
      simp only [asmAsmToDisplay, item, DisplayExprRanged]
      exact Source.rangedItem₂ (by decide) (number_ranged n)
        (holMlStringWitness_wordToDisplay w)

end Flapjack.Compiler.Backend.PresLang.Asm
