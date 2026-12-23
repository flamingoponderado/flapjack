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

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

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

/-- Byte-range of a printed number: the ASCII decimal digits. -/
private theorem number_ranged (n : Nat) : DisplayExprRanged (number n) := by
  simp only [number, DisplayExprRanged]
  exact Flapjack.Pancake.PanLang.nameRanged_toString n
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
    branch or FFI operation, over the exact `asm_with_lab` carrier. The labels
    are anonymous `mlstring` literals and the word/register payloads use the
    reviewed `BitVec width` rendering, so the declaration carries the empty
    `names_as_string` form together with `words_as_type_indexed_bitvec`. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "lab_asm_to_display_def" 1255
  (names_as_string := []) (names_as_string_boundary := []) (words_as_type_indexed_bitvec)]
def labAsmToDisplay {width : Nat} [NeZero width] (names : Spt MlString)
    (op : LabLang.AsmWithLab HolCmp (HolRegImm width) MlString) : DisplayExpr :=
  match op with
  | .jump (.lab s n) => item "jump" [label names s, number n]
  | .jumpCmp cmp r imm (.lab s n) =>
      item "jump_cmp"
        [.tuple [Asm.comparison cmp, number r, Asm.regImm imm.toWordRegImm],
          label names s, number n]
  | .call (.lab s n) => item "call" [label names s, number n]
  | .locValue r (.lab s n) => item "loc_value" [number r, label names s, number n]
  | .callFFI name => item "call_FFI" [.string (Source.byteString name)]
  | .install => .string "install"
  | .halt => .string "halt"

/-- Byte-range witness for `labAsmToDisplay`: the attached labels, the
comparison/register tuple and every FFI name are byte-rangeable. -/
theorem holMlStringWitness_labAsmToDisplay {width : Nat} [NeZero width]
    (names : Spt MlString) (op : LabLang.AsmWithLab HolCmp (HolRegImm width) MlString) :
    DisplayExprRanged (labAsmToDisplay names op) := by
  cases op with
  | jump target =>
      cases target with
      | lab s n =>
          simp only [labAsmToDisplay, item, label, DisplayExprRanged]
          refine ⟨by decide, ?_⟩
          intro child hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simp only [DisplayExprRanged]
            exact Clos.holMlStringWitness_attachName names (some s)
          · rw [List.mem_singleton] at hc
            rw [hc]
            exact number_ranged n
  | jumpCmp cmp r imm target =>
      cases target with
      | lab s n =>
          simp only [labAsmToDisplay, item, label, DisplayExprRanged]
          refine ⟨by decide, ?_⟩
          intro child hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simp only [DisplayExprRanged]
            intro sub hs
            rcases List.mem_cons.mp hs with rfl | hs
            · exact Asm.holMlStringWitness_asmCmpToDisplay cmp
            · rcases List.mem_cons.mp hs with rfl | hs
              · exact number_ranged r
              · rw [List.mem_singleton] at hs
                rw [hs]
                exact Asm.holMlStringWitness_asmRegImmToDisplay imm.toWordRegImm
          · rcases List.mem_cons.mp hc with rfl | hc
            · simp only [DisplayExprRanged]
              exact Clos.holMlStringWitness_attachName names (some s)
            · rw [List.mem_singleton] at hc
              rw [hc]
              exact number_ranged n
  | call target =>
      cases target with
      | lab s n =>
          simp only [labAsmToDisplay, item, label, DisplayExprRanged]
          refine ⟨by decide, ?_⟩
          intro child hc
          rcases List.mem_cons.mp hc with rfl | hc
          · simp only [DisplayExprRanged]
            exact Clos.holMlStringWitness_attachName names (some s)
          · rw [List.mem_singleton] at hc
            rw [hc]
            exact number_ranged n
  | locValue r target =>
      cases target with
      | lab s n =>
          simp only [labAsmToDisplay, item, label, DisplayExprRanged]
          refine ⟨by decide, ?_⟩
          intro child hc
          rcases List.mem_cons.mp hc with rfl | hc
          · exact number_ranged r
          · rcases List.mem_cons.mp hc with rfl | hc
            · simp only [DisplayExprRanged]
              exact Clos.holMlStringWitness_attachName names (some s)
            · rw [List.mem_singleton] at hc
              rw [hc]
              exact number_ranged n
  | callFFI name =>
      simp only [labAsmToDisplay, item, DisplayExprRanged]
      exact Source.rangedItem₁ (by decide) (by
        simp only [DisplayExprRanged]
        exact Source.nameRanged_byteString name)
  | install =>
      simp only [labAsmToDisplay, DisplayExprRanged]
      decide
  | halt =>
      simp only [labAsmToDisplay, DisplayExprRanged]
      decide

/-- HOL `lab_line_to_display_def` (`presLangScript.sml:1276`): the labelled
    assembly line over the exact `line` carrier, with encoding and location
    metadata omitted. Labels are anonymous `mlstring` literals and the payload
    words use the reviewed `BitVec width` rendering, so the declaration carries
    the empty `names_as_string` form with `words_as_type_indexed_bitvec`. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "lab_line_to_display_def" 1276
  (names_as_string := []) (names_as_string_boundary := []) (words_as_type_indexed_bitvec)]
def labLineToDisplay {width : Nat} [NeZero width] (names : Spt MlString) :
    LabLang.Line (LabLang.AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (LabLang.AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width) → DisplayExpr
  | .label s n _ => item "label" [label names s, number n]
  | .asm (.asmi inst) _ _ => item "asm" [Asm.asmAsmToDisplay inst]
  | .asm (.cbw r1 r2) _ _ => item "cbw" [number r1, number r2]
  | .asm (.shareMem mop r a) _ _ =>
      item "share_mem" [Asm.memoryOp mop, number r, Asm.address a.toWordLangAddr]
  | .labAsm op _ _ _ => labAsmToDisplay names op

/-- Byte-range witness for `labLineToDisplay`: labels, assembly payloads and
shared-memory operands are byte-rangeable. -/
theorem holMlStringWitness_labLineToDisplay {width : Nat} [NeZero width]
    (names : Spt MlString)
    (l : LabLang.Line (LabLang.AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
      (LabLang.AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width)) :
    DisplayExprRanged (labLineToDisplay names l) := by
  cases l with
  | label s n len =>
      simp only [labLineToDisplay, item, label, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [DisplayExprRanged]
        exact Clos.holMlStringWitness_attachName names (some s)
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged n
  | asm instruction encoded len =>
      cases instruction with
      | asmi inst =>
          simp only [labLineToDisplay, item, DisplayExprRanged]
          exact Source.rangedItem₁ (by decide) (Asm.holMlStringWitness_asmAsmToDisplay inst)
      | cbw r1 r2 =>
          simp only [labLineToDisplay, item, DisplayExprRanged]
          exact Source.rangedItem₂ (by decide) (number_ranged r1) (number_ranged r2)
      | shareMem mop r a =>
          simp only [labLineToDisplay, item, DisplayExprRanged]
          exact Source.rangedItem₃ (by decide) (Asm.holMlStringWitness_asmMemOpToDisplay mop)
            (number_ranged r) (Asm.holMlStringWitness_asmAddrToDisplay a.toWordLangAddr)
  | labAsm op pos encoded len =>
      simp only [labLineToDisplay]
      exact holMlStringWitness_labAsmToDisplay names op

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

/-- Production helper: a section is its resolved label followed by its
rendered lines over the generic carriers used by the executed display path. -/
private def sectionDisplay (names : Spt MlString) (sec : Section width) : DisplayExpr :=
  .list (label names sec.sectionId :: sec.lines.map (line names))

/-- HOL `lab_fun_to_display_def` (`presLangScript.sml:1289`): a section is the
    `List` of its resolved name followed by its rendered lines, over the exact
    `sec`/`line` carriers. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "lab_fun_to_display_def" 1289
  (names_as_string := []) (names_as_string_boundary := []) (words_as_type_indexed_bitvec)]
def labFunToDisplay {width : Nat} [NeZero width] (names : Spt MlString)
    (sec : LabLang.Section
      (LabLang.Line (LabLang.AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
        (LabLang.AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))) :
    DisplayExpr :=
  .list (label names sec.sectionId :: sec.lines.map (labLineToDisplay names))

/-- Byte-range witness for `labFunToDisplay`: the section label and every
rendered line. -/
theorem holMlStringWitness_labFunToDisplay {width : Nat} [NeZero width]
    (names : Spt MlString)
    (sec : LabLang.Section
      (LabLang.Line (LabLang.AsmOrCbw (HolAsm width) HolMemop (HolAddr width))
        (LabLang.AsmWithLab HolCmp (HolRegImm width) MlString) (BitVec width))) :
    DisplayExprRanged (labFunToDisplay names sec) := by
  simp only [labFunToDisplay, label, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    exact Clos.holMlStringWitness_attachName names (some sec.sectionId)
  · rw [List.mem_map] at hc
    obtain ⟨l, -, rfl⟩ := hc
    exact holMlStringWitness_labLineToDisplay names l

/-- Render sections in order using the original two-newline separator. -/
def sections (names : Spt MlString) (ss : List (Section width)) : List String :=
  mapAppendDisplayStrings (fun sec =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (sectionDisplay names sec))) ss

/-- Encode byte-valued display characters as original CakeML bytes. -/
def sectionBytes (names : Spt MlString) (ss : List (Section width)) : List HolChar :=
  (sections names ss).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `lab_to_strs_def` (`presLangScript.sml:1571`): render the labelled
    sections with CakeML's two-newline separator, over the exact `sec` carrier.
    The separator and every payload are rendered with Lean `String` through the
    reviewed `mapAppendDisplayStrings`/`displayStrTreeToStrings`/
    `displayToStrTree` layer, so the declaration carries the
    `str_tree_as_strings` qualifier; `holStrTreeWitness_labToStrs` proves every
    fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "lab_to_strs_def" 1571
  (str_tree_as_strings)]
def labToStrs {width : Nat} [NeZero width] (names : Spt MlString)
    (ss : List (LabSem.LabSectionHOL width)) : List String :=
  mapAppendDisplayStrings
    (fun sec => displayStrTreeToStrings "\n\n" (displayToStrTree (labFunToDisplay names sec))) ss


/-- Byte-range witness for `labToStrs`: every rendered section tree. -/
theorem holStrTreeWitness_labToStrs {width : Nat} [NeZero width] (names : Spt MlString)
    (ss : List (LabSem.LabSectionHOL width)) :
    ∀ sec ∈ ss, DisplayStrTreeRanged (displayToStrTree (labFunToDisplay names sec)) := by
  intro sec hs
  exact displayToStrTree_ranged (holMlStringWitness_labFunToDisplay names sec)
end Flapjack.Compiler.Backend.PresLang.Lab
