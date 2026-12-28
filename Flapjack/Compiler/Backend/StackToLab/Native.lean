module

public import Flapjack.Compiler.Backend.StackToLab
public import Flapjack.Compiler.Backend.StackLang.Prog
public import Flapjack.Compiler.Backend.LabSem.State

@[expose] public section

/-!
# Native Stack-to-Lab lowering

Counterpart of `stack_to_labScript.sml:19-136`. These definitions use the
single-width native Stack AST, native assembler payloads, faithful `MlString`,
and byte-word caches. The only carrier translation is positive-width `BitVec`.

The recursive result preserves HOL's actual `misc$app_list` tree: its locally
overloaded `++` retains listScript's left-associative fixity. The generic
callback-based `flattenApp` remains separate infrastructure and builds a
different, right-associated tree even where flattening yields equal lines.
`nextLab` is instantiated at the native carriers; its complete traversal and
label-seed clauses match `stack_allocScript.sml:649-662`.

This native definition group is a proof-side prerequisite. The executed
compiler still uses its existing lowering route; production replacement and
full encoding/initialization correctness remain open fleet work.
-/

namespace Flapjack.Compiler.Backend.StackToLab
open Flapjack.Compiler.Backend.StackLang Flapjack.Compiler.Backend.LabLang
open Flapjack.Compiler.Backend.LabSem Flapjack.Compiler.Encoders.Asm

/-- Optional list lookup with the original explicit out-of-range zero. -/
@[hol "cakeml/compiler/backend/stack_to_labScript.sml" "find_lab_def"]
def findLabHOL (index : Nat) (labels : List Nat) : Nat :=
  (labels[index]?).getD 0

/-- The eight native comparison-negation equations. -/
@[hol "cakeml/compiler/backend/stack_to_labScript.sml" "negate_def"]
def negateHOL : HolCmp → HolCmp
  | .less => .notLess
  | .equal => .notEqual
  | .lower => .notLower
  | .test => .notTest
  | .notLess => .less
  | .notEqual => .equal
  | .notLower => .lower
  | .notTest => .test

/-- The two native direct/indirect jump equations, including empty caches. -/
@[hol "cakeml/compiler/backend/stack_to_labScript.sml" "compile_jump_def"
  (words_as_type_indexed_bitvec)]
def compileJumpHOL {width : Nat} [NeZero width] (target : Sum Nat Nat) :
    Line (AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (AsmWithLab HolCmp (HolRegImm width) Flapjack.Basis.Pure.MlString.MlString)
      (BitVec width) :=
  match target with
  | .inl sectionId => .labAsm (.jump (.lab sectionId 0)) 0 [] 0
  | .inr register => .asm (.asmi (.jumpReg register)) [] 0

/-- The label of a statement that is a single `break` or `continue`. Flapjack
extension, no HOL counterpart. -/
def jumpLabHOL {width : Nat} [NeZero width] (conts breaks : List Nat) :
    HolProg width → Option Nat
  | .break index => some (findLabHOL index breaks)
  | .continue index => some (findLabHOL index conts)
  | .seq first second => if stackIsSkip first then jumpLabHOL conts breaks second else none
  | _ => none

/-- `flatten` with a layout hint. The result is the code in line, whether control never reaches
the end of the code in line, the next free label, and the cold code, which goes behind the whole
function. `hint label` is asked at every conditional that needs a label of its own: 1 sends the
`else` branch behind the function, 2 the `then` branch, and with anything else both stay in line as
in HOL. The correctness theorem holds for every hint. A conditional always takes two labels, so the
labels do not depend on the hints. With no hint the lines are those of HOL's `flatten_def` up to the
numbering of labels. -/
def flattenHOL {width : Nat} [NeZero width] (hint : Nat → Nat)
    (tail : Bool) (program : HolProg width) (sectionId next : Nat)
    (conts breaks : List Nat) :
    AppList (LabLineHOL width) × Bool × Nat × AppList (LabLineHOL width) :=
    match program with
    | .tick => (.list [.asm (.asmi (.inst .skip)) [] 0], false, next, .nil)
    | .inst instruction => (.list [.asm (.asmi (.inst instruction)) [] 0], false, next, .nil)
    | .halt _ => (.list [.labAsm .halt 0 [] 0], true, next, .nil)
    | .seq first second =>
        let (xs, nr1, next, cx) := flattenHOL hint false first sectionId next conts breaks
        let (ys, nr2, next, cy) := flattenHOL hint false second sectionId next conts breaks
        ((if tail then .append (.append xs (.list [.label sectionId 1 0])) ys else .append xs ys),
          nr1 || nr2, next, .append cx cy)
    | .ite condition register right thenBranch elseBranch =>
        let (xs, nr1, next, cx) := flattenHOL hint false thenBranch sectionId next conts breaks
        let (ys, nr2, next, cy) := flattenHOL hint false elseBranch sectionId next conts breaks
        if stackIsSkip thenBranch && stackIsSkip elseBranch then
          (.list [], false, next, .nil)
        else if (jumpLabHOL conts breaks thenBranch).isSome then
          (.append (.list [.labAsm (.jumpCmp condition register right
              (.lab sectionId ((jumpLabHOL conts breaks thenBranch).getD 0))) 0 [] 0])
            ys, nr2, next, cy)
        else if (jumpLabHOL conts breaks elseBranch).isSome then
          (.append (.list [.labAsm (.jumpCmp (negateHOL condition) register right
              (.lab sectionId ((jumpLabHOL conts breaks elseBranch).getD 0))) 0 [] 0])
            xs, nr1, next, cx)
        else if hint next = 1 then
          (.append (.append (.list [.labAsm (.jumpCmp (negateHOL condition) register right (.lab sectionId next)) 0 [] 0])
            xs) (.list [.label sectionId (next + 1) 0]), nr1 && nr2, next + 2,
            .append (.append cx cy) (.append (.append (.list [.label sectionId next 0]) ys)
              (.list [.labAsm (.jump (.lab sectionId (next + 1))) 0 [] 0])))
        else if hint next = 2 then
          (.append (.append (.list [.labAsm (.jumpCmp condition register right (.lab sectionId next)) 0 [] 0])
            ys) (.list [.label sectionId (next + 1) 0]), nr1 && nr2, next + 2,
            .append (.append cx cy) (.append (.append (.list [.label sectionId next 0]) xs)
              (.list [.labAsm (.jump (.lab sectionId (next + 1))) 0 [] 0])))
        else if stackIsSkip thenBranch then
          (.append (.append (.list [.labAsm (.jumpCmp condition register right (.lab sectionId next)) 0 [] 0])
            ys) (.list [.label sectionId next 0]), false, next + 2, cy)
        else if stackIsSkip elseBranch then
          (.append (.append (.list [.labAsm (.jumpCmp (negateHOL condition) register right (.lab sectionId next)) 0 [] 0])
            xs) (.list [.label sectionId next 0]), false, next + 2, cx)
        else if nr1 then
          (.append (.append (.append (.list [.labAsm (.jumpCmp (negateHOL condition) register right (.lab sectionId next)) 0 [] 0])
            xs) (.list [.label sectionId next 0])) ys, nr2, next + 2, .append cx cy)
        else if nr2 then
          (.append (.append (.append (.list [.labAsm (.jumpCmp condition register right (.lab sectionId next)) 0 [] 0])
            ys) (.list [.label sectionId next 0])) xs, nr1, next + 2, .append cx cy)
        else
          (.append (.append (.append (.append
            (.list [.labAsm (.jumpCmp condition register right (.lab sectionId next)) 0 [] 0]) ys)
            (.list [.labAsm (.jump (.lab sectionId (next + 1))) 0 [] 0,
                .label sectionId next 0])) xs) (.list [.label sectionId (next + 1) 0]), nr1 && nr2, next + 2, .append cx cy)
    | .loop body =>
        let continueLabel := next
        let breakLabel := next + 1
        let (xs, _, nextAfterBody, cx) := flattenHOL hint false body sectionId (next + 2)
          (continueLabel :: conts) (breakLabel :: breaks)
        (.append (.append (.list [.label sectionId continueLabel 0]) xs)
            (.list [.labAsm (.jump (.lab sectionId continueLabel)) 0 [] 0,
              .label sectionId breakLabel 0]), false, nextAfterBody, cx)
    | .raise register => (.list [.asm (.asmi (.jumpReg register)) [] 0], true, next, .nil)
    | .ret register => (.list [.asm (.asmi (.jumpReg register)) [] 0], true, next, .nil)
    | .break index =>
        (.list [.labAsm (.jump (.lab sectionId (findLabHOL index breaks))) 0 [] 0], true, next, .nil)
    | .continue index =>
        (.list [.labAsm (.jump (.lab sectionId (findLabHOL index conts))) 0 [] 0], true, next, .nil)
    | .rawCall target => (.list [.labAsm (.jump (.lab target 1)) 0 [] 0], true, next, .nil)
    | .call none target _ => (.list [compileJumpHOL target], true, next, .nil)
    | .call (some (returnProgram, linkRegister, returnSection, returnLabel)) target handler =>
        let (xs, nr1, next, cx) := flattenHOL hint false returnProgram sectionId next conts breaks
        let prelude := .append
          (.list [.labAsm (.locValue linkRegister (.lab returnSection returnLabel)) 0 [] 0,
            compileJumpHOL target, .label returnSection returnLabel 0]) xs
        match handler with
        | none => (prelude, nr1, next, cx)
        | some (handlerProgram, handlerSection, handlerLabel) =>
            let (ys, nr2, next, cy) := flattenHOL hint false handlerProgram sectionId next conts breaks
            (.append prelude
              (.append (.append (.list [.labAsm (.jump (.lab sectionId next)) 0 [] 0,
                  .label handlerSection handlerLabel 0]) ys)
                (.list [.label sectionId next 0])), nr1 && nr2, next + 1, .append cx cy)
    | .jumpLower left right target =>
        (.list [.labAsm (.jumpCmp .lower left (.reg right) (.lab target 0)) 0 [] 0], false, next, .nil)
    | .ffi function _ _ _ _ returnAddress =>
        (.list [.labAsm (.locValue returnAddress (.lab sectionId next)) 0 [] 0,
          .labAsm (.callFFI function) 0 [] 0, .label sectionId next 0], false, next + 1, .nil)
    | .locValue register label entry =>
        (.list [.labAsm (.locValue register (.lab label entry)) 0 [] 0], false, next, .nil)
    | .install _ _ _ _ returnAddress =>
        (.list [.labAsm (.locValue returnAddress (.lab sectionId next)) 0 [] 0,
          .labAsm .install 0 [] 0, .label sectionId next 0], false, next + 1, .nil)
    | .shMemOp operator register address =>
        (.list [.asm (.shareMem operator register address) [] 0], false, next, .nil)
    | .codeBufferWrite left right => (.list [.asm (.cbw left right) [] 0], false, next, .nil)
    | _ => (.list [], false, next, .nil)
termination_by sizeOf program
decreasing_by all_goals decreasing_trivial

/-- The original root-constructor test; it does not inspect nested programs. -/
@[hol "cakeml/compiler/backend/stack_to_labScript.sml" "is_Seq_def"
  (words_as_type_indexed_bitvec)]
def isSeqHOL {width : Nat} [NeZero width] : HolProg width → Bool
  | .seq _ _ => true
  | _ => false

/-- The section of a function: the code in line, the cold code, the final label. HOL's
`prog_to_section_def` with a layout hint. -/
def progToSectionHOL {width : Nat} [NeZero width] (layout : Nat → Nat → Nat)
    (input : Nat × HolProg width) : Section (LabLineHOL width) :=
  let (sectionId, program) := input
  let (lines, _, next, cold) := flattenHOL (layout sectionId) true program sectionId
    (Flapjack.Compiler.Backend.StackAlloc.nextLab program 2) [] []
  { sectionId := sectionId
    lines := appListAppend (.append (.append lines cold)
      (.list [.label sectionId (if isSeqHOL program then next else 1) 0])) }

end Flapjack.Compiler.Backend.StackToLab
