module

public import Flapjack.Compiler.Backend.PresLang.Asm
public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.PresLang.Data
public import Flapjack.Compiler.Backend.LabLang
public import Flapjack.Compiler.Backend.LabSem.State

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Labelled-assembly explorer display, following the `lab_*_to_display_def`
and `lab_to_strs_def` definitions in `presLangScript.sml`. The representation
uses the existing generic Lean assembly carriers and String-backed display
tree, so it is untagged pending representation review. The explorer driver
does not yet execute it. -/
namespace Flapjack.Compiler.Backend.PresLang.Lab
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend
open Flapjack.Compiler.Encoders.Asm

abbrev Operation (width : Nat) := LabLang.AsmWithLab Cmp (WordRegImm (BitVec width)) MlString
abbrev Instruction (width : Nat) := LabLang.AsmOrCbw (AsmData width) WordMemOp (WordLangAddr (BitVec width))
abbrev Line (width : Nat) := LabLang.Line (Instruction width) (Operation width) (BitVec width)
abbrev Section (width : Nat) := LabLang.Section (Line width)

private def assemblyFromHol {width : Nat} [NeZero width] : HolAsm width → AsmData width
  | .inst i => .inst i.toWordLangInst
  | .jump w => .jump w
  | .jumpCmp c r imm w => .jumpCmp c r imm.toWordRegImm w
  | .call w => .call w
  | .jumpReg r => .jumpReg r
  | .loc r w => .loc r w

private def operationFromHol {width : Nat} [NeZero width] :
    LabLang.AsmWithLab Cmp (HolRegImm width) MlString → Operation width
  | .jump target => .jump target
  | .jumpCmp c r imm target => .jumpCmp c r imm.toWordRegImm target
  | .call target => .call target
  | .locValue r target => .locValue r target
  | .callFFI name => .callFFI name
  | .install => .install
  | .halt => .halt

private def lineFromHol {width : Nat} [NeZero width] : LabSem.LabLineHOL width → Line width
  | .label s n len => .label s n len
  | .asm (.asmi inst) encoded len => .asm (.asmi (assemblyFromHol inst)) encoded len
  | .asm (.cbw a b) encoded len => .asm (.cbw a b) encoded len
  | .asm (.shareMem op r addr) encoded len => .asm (.shareMem op r addr.toWordLangAddr) encoded len
  | .labAsm op pos encoded len => .labAsm (operationFromHol op) pos encoded len

/-- Convert the source-shaped labelled program through the existing checked
assembly payload codecs, retaining labels and encoding metadata. -/
def fromHol {width : Nat} [NeZero width] (program : LabSem.LabProgHOL width) : List (Section width) :=
  program.map fun sec => ⟨sec.sectionId, sec.lines.map lineFromHol⟩

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def label (names : Spt MlString) (sec : Nat) : DisplayExpr :=
  .string (Clos.attachName names (some sec))

/-- Render a labelled branch or FFI operation. -/
def operation (names : Spt MlString) : Operation width → DisplayExpr
  | .jump (.lab s n) => item "jump" [label names s, number n]
  | .jumpCmp cmp r imm (.lab s n) => item "jump_cmp"
      [.tuple [Asm.comparison cmp, number r, Asm.regImm imm], label names s, number n]
  | .call (.lab s n) => item "call" [label names s, number n]
  | .locValue r (.lab s n) => item "loc_value" [number r, label names s, number n]
  | .callFFI name => item "call_FFI" [.string (Source.byteString name)]
  | .install => .string "install"
  | .halt => .string "halt"

/-- Render a LabLang line; machine encoding and location metadata are
intentionally omitted, as in the original explorer. -/
def line (names : Spt MlString) : Line width → DisplayExpr
  | .label s n _ => item "label" [label names s, number n]
  | .asm (.asmi inst) _ _ => item "asm" [Asm.assembly inst]
  | .asm (.cbw a b) _ _ => item "cbw" [number a, number b]
  | .asm (.shareMem op r addr) _ _ => item "share_mem" [Asm.memoryOp op, number r, Asm.address addr]
  | .labAsm op _ _ _ => operation names op

/-- HOL `lab_asm_to_display_def` (`presLangScript.sml:1255`): the labelled
    branch or FFI operation.  Untagged for the module's `String`-versus-
    `mlstring` reason. -/
def labAsmToDisplay (names : Spt MlString) (op : Operation width) : DisplayExpr :=
  operation names op

/-- HOL `lab_line_to_display_def` (`presLangScript.sml:1276`): the labelled
    assembly line, with encoding and location metadata omitted.  Untagged for
    the same reason. -/
def labLineToDisplay (names : Spt MlString) (l : Line width) : DisplayExpr :=
  line names l

/-- HOL `ws_to_display_def` (`presLangScript.sml:1339`): each `(flag, word)`
    pair as a two-element tuple.  The word payload is rendered through the
    `CakeDisplayWord` instance and no named binder carries an `mlstring`, so the
    qualifiers use the empty-list form plus `cake_display_word`;
    `holMlStringWitness_wsToDisplay` proves the result byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "ws_to_display_def" 1339
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def wsToDisplay [CakeDisplayWord α] : List (Bool × α) → List DisplayExpr
  | [] => []
  | (b, x) :: xs =>
      .tuple [Data.boolToDisplay b, wordToDisplay x] :: wsToDisplay xs

/-- Byte-range witness for `wsToDisplay`: every pair's `True`/`False` literal
    and word payload. -/
theorem holMlStringWitness_wsToDisplay {α : Type u_1} [CakeDisplayWord α]
    (ws : List (Bool × α)) : DisplayExprRanged (.list (wsToDisplay ws)) := by
  induction ws with
  | nil =>
    simp only [wsToDisplay, DisplayExprRanged]
    intro child hc
    simp at hc
  | cons hd tl ih =>
    obtain ⟨b, x⟩ := hd
    simp only [wsToDisplay, DisplayExprRanged]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [DisplayExprRanged]
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact Data.holMlStringWitness_boolToDisplay b
      · rw [List.mem_singleton] at he
        rw [he]
        exact holMlStringWitness_wordToDisplay x
    · simp only [DisplayExprRanged] at ih
      exact ih d hd

/-- The reviewed `CakeDisplayWord` instance used by `wsToDisplay`. -/
theorem holCakeDisplayWordWitness_wsToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- HOL `lab_fun_to_display_def` (`presLangScript.sml:1289`): a section is the
`List` of its resolved name followed by its rendered lines. -/
def labFunToDisplay (names : Spt MlString) (sec : Section width) : DisplayExpr :=
  .list (label names sec.sectionId :: sec.lines.map (line names))

/-- Render sections in order using the original two-newline separator. -/
def sections (names : Spt MlString) (ss : List (Section width)) : List String :=
  mapAppendDisplayStrings (fun sec =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (labFunToDisplay names sec))) ss

/-- Encode byte-valued display characters as original CakeML bytes. -/
def sectionBytes (names : Spt MlString) (ss : List (Section width)) : List HolChar :=
  (sections names ss).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `lab_to_strs_def` (`presLangScript.sml:1571`): render the labelled
    sections with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def labToStrs (names : Spt MlString) (ss : List (Section width)) : List String :=
  sections names ss

end Flapjack.Compiler.Backend.PresLang.Lab
