module

public import Flapjack.Display
public import Flapjack.Pancake.PanLang.Decl
public import Flapjack.Pancake.PanLang.ProgHOLInduction
public import Flapjack.Pancake.CrepLang.Prog
public import Flapjack.Pancake.LoopLang
public import Flapjack.Pancake.PanLang.NameRangedToString
public import Flapjack.Basis.Pure.MlString.Escape
public import Flapjack.Compiler.Backend.PresLang.Data
public import Flapjack.Compiler.Backend.PresLang.Asm
public import Flapjack.Compiler.Backend.PresLang.Source
public import Flapjack.Compiler.Backend.PresLang.Clos

@[expose] public section

/-!
Source-shaped display printers for `cakeml/pancake/pan_passesScript.sml`.
The carriers are the exact word-indexed Pancake/Crepe/Loop datatypes; HOL
`mlstring` display payloads are rendered as Lean `String` through the reviewed
display tree. -/

namespace Flapjack.Pancake.PanPasses

open Flapjack Flapjack.Pancake.PanLang Flapjack.Compiler.Backend.PresLang
open Flapjack.Basis.Pure.MlString Flapjack.Basis.Pure.MlString.MlString

/-- HOL `opsize_to_display_def` (`pan_passesScript.sml:112-116`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "opsize_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])]
def opSizeToDisplayHOL : OpSize → DisplayExpr
  | .op8 => Data.emptyItem "byte"
  | .op16 => Data.emptyItem "word16"
  | .opW => Data.emptyItem "word"
  | .op32 => Data.emptyItem "word32"

/-- HOL `insert_es_def` (`pan_passesScript.sml:118-121`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "insert_es_def"
  (names_as_string := []) (names_as_string_boundary := [])]
def insertEsHOL : DisplayExpr → List DisplayExpr → DisplayExpr
  | .string name, children => .item none name children
  | value, _ => value

/-- HOL `varkind_to_str_def` (`pan_passesScript.sml:123-127`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "varkind_to_str_def"]
def varKindToStrHOL : VarKind → MlS
  | .global => ofString "global"
  | .local => ofString "local"

/-- HOL `primop_to_display_def` (`pan_passesScript.sml:129-131`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "primop_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])]
def primOpToDisplayHOL : PrimOp → DisplayExpr
  | .addCarry => Data.emptyItem "AddCarry"

/-- HOL `dest_annot_def` (`pan_passesScript.sml:179-181`) over the exact
`ProgHOL`/`MlS` carriers. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "dest_annot_def"
  (words_as_type_indexed_bitvec)]
def destAnnotHOL {width : Nat} [NeZero width] : ProgHOL width →
    Option (MlS × MlS)
  | .annot tag text => some (tag, text)
  | _ => none

/-- HOL `pan_seqs_def` (`pan_passesScript.sml:184-190`) over the exact
`ProgHOL` carrier, preserving the `AppList` spine. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "pan_seqs_def"
  (words_as_type_indexed_bitvec)]
def panSeqsHOL {width : Nat} [NeZero width] : ProgHOL width → AppList (ProgHOL width)
  | .seq first second =>
      match destAnnotHOL first with
      | none => .append (panSeqsHOL first) (panSeqsHOL second)
      | some _ => .list [.seq first second]
  | program => .list [program]
termination_by program => sizeOf program
decreasing_by all_goals decreasing_trivial

private theorem sizeOf_le_of_mem_appListAppend {α : Type} [SizeOf α]
    (xs : AppList α) (a : α) (h : a ∈ appListAppend xs) :
    sizeOf a ≤ sizeOf xs := by
  induction xs with
  | nil => simp [appListAppend, appendAux] at h
  | list values =>
      simp only [appListAppend, appendAux, List.append_nil] at h
      have hlt := List.sizeOf_lt_of_mem h
      simp only [AppList.list.sizeOf_spec]
      omega
  | append left right ihLeft ihRight =>
      have happ := (appListAppend_thm_sameType left right ([] : List α)).1
      rw [happ] at h
      simp only [List.mem_append] at h
      rcases h with h | h
      · have := ihLeft h
        simp only [AppList.append.sizeOf_spec]
        omega
      · have := ihRight h
        simp only [AppList.append.sizeOf_spec]
        omega

private theorem mem_panSeqsHOL_size_le {width : Nat} [NeZero width]
    (program a : ProgHOL width) (h : a ∈ appListAppend (panSeqsHOL program)) :
    sizeOf a ≤ sizeOf program := by
  induction program using progHOL_sizeOf_induction with
  | step program ih =>
      cases program with
      | seq first second =>
          simp only [panSeqsHOL] at h
          split at h
          · have happ :=
              (appListAppend_thm_sameType (panSeqsHOL first) (panSeqsHOL second)
                ([] : List (ProgHOL width))).1
            rw [happ] at h
            simp only [List.mem_append] at h
            rcases h with h | h
            · have hle := ih first (by
                simp only [ProgHOL.seq.sizeOf_spec]
                omega) h
              simp only [ProgHOL.seq.sizeOf_spec]
              omega
            · have hle := ih second (by
                simp only [ProgHOL.seq.sizeOf_spec]
                omega) h
              simp only [ProgHOL.seq.sizeOf_spec]
              omega
          · simp only [appListAppend, appendAux, List.append_nil, List.mem_singleton] at h
            subst h
            exact Nat.le_refl _
      | _ =>
          simp only [panSeqsHOL, appListAppend, appendAux, List.append_nil,
            List.mem_singleton] at h
          subst h
          exact Nat.le_refl _

/-- HOL `pan_exp_to_display_def` (`pan_passesScript.sml:133-178`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "pan_exp_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def panExpToDisplay {width : Nat} [NeZero width] : ExpHOL width → DisplayExpr
  | .const value => itemWithWord "Const" value
  | .var kind name =>
      .item none "Var" [.string (Source.byteString (varKindToStrHOL kind)),
        .string (Source.byteString name)]
  | .rstruct fields => .item none "RawStruct" (fields.map panExpToDisplay)
  | .rfield index value =>
      .item none "RawField" [Data.numToDisplay index, panExpToDisplay value]
  | .nstruct name fields =>
      .item none "NamedStruct"
        (.string (Source.byteString name) ::
          fields.map (fun entry =>
            .tuple [.string (Source.byteString entry.1), .string ":=",
              panExpToDisplay entry.2]))
  | .nfield field value =>
      .item none "NamedField"
        [.string (Source.byteString field), panExpToDisplay value]
  | .load shape address =>
      .item none "MemLoad"
        [.string (Source.byteString (shapeToStrHOL shape)), panExpToDisplay address]
  | .load32 address => .item none "MemLoad32" [panExpToDisplay address]
  | .loadByte address => .item none "MemLoadByte" [panExpToDisplay address]
  | .op operator args =>
      insertEsHOL (Asm.asmBinopToDisplay operator) (args.map panExpToDisplay)
  | .panop _ args => .item none "Mul" (args.map panExpToDisplay)
  | .cmp operator left right =>
      insertEsHOL (Asm.asmCmpToDisplay operator)
        [panExpToDisplay left, panExpToDisplay right]
  | .shift operator left right =>
      insertEsHOL (Source.shiftToDisplay operator)
        [panExpToDisplay left, panExpToDisplay right]
  | .baseAddr => .item none "BaseAddr" []
  | .topAddr => .item none "TopAddr" []
  | .bytesInWord => .item none "BytesInWord" []
termination_by expression => sizeOf expression
decreasing_by
  simp_wf
  all_goals
    first
      | decreasing_trivial
      | (rename_i h
         have hmem := List.sizeOf_lt_of_mem h
         have hps : sizeOf entry.snd < sizeOf entry := by
           cases entry
           simp +arith
         simp only [ExpHOL.nstruct.sizeOf_spec]
         omega)

/-- HOL `crep_exp_to_display_def` (`pan_passesScript.sml:348-372`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "crep_exp_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def crepExpToDisplay {width : Nat} [NeZero width] :
    CrepExpHOL width → DisplayExpr
  | .const value => itemWithWord "Const" value
  | .loadGlob value => itemWithWord "LoadGlob" value
  | .var name => .item none "Var" [Data.numToDisplay name]
  | .baseAddr => .item none "BaseAddr" []
  | .topAddr => .item none "TopAddr" []
  | .load address => .item none "MemLoad" [crepExpToDisplay address]
  | .load32 address => .item none "MemLoad32" [crepExpToDisplay address]
  | .loadByte address => .item none "MemLoadByte" [crepExpToDisplay address]
  | .cmp operator left right =>
      insertEsHOL (Asm.asmCmpToDisplay operator)
        [crepExpToDisplay left, crepExpToDisplay right]
  | .op operator args =>
      insertEsHOL (Asm.asmBinopToDisplay operator) (args.map crepExpToDisplay)
  | .crepOp _ args => .item none "Mul" (args.map crepExpToDisplay)
  | .shift operator left right =>
      insertEsHOL (Source.shiftToDisplay operator)
        [crepExpToDisplay left, crepExpToDisplay right]
termination_by expression => sizeOf expression
decreasing_by
  all_goals decreasing_trivial

def loopOpLabel : String := "Op"

/-- HOL `loop_exp_to_display_def` (`pan_passesScript.sml:508-530`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "loop_exp_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def loopExpToDisplay {width : Nat} [NeZero width] :
    HolLoopExp width → DisplayExpr
  | .const value => itemWithWord "Const" value
  | .var name => Data.itemWithNum "Var" name
  | .baseAddr => .item none "BaseAddr" []
  | .topAddr => .item none "TopAddr" []
  | .lookup address => itemWithWord "Lookup" address
  | .load address => .item none "MemLoad" [loopExpToDisplay address]
  | .op operator args =>
      .item none loopOpLabel
        (Asm.asmBinopToDisplay operator :: args.map loopExpToDisplay)
  | .shift operator left right =>
      .item none "Shift"
        [Source.shiftToDisplay operator, loopExpToDisplay left, loopExpToDisplay right]
termination_by expression => sizeOf expression
decreasing_by
  all_goals decreasing_trivial

/-- HOL `crep_seqs_def` (`pan_passesScript.sml:374-378`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "crep_seqs_def"
  (words_as_type_indexed_bitvec)]
def crepSeqsHOL {width : Nat} [NeZero width] :
    CrepProgHOL width → AppList (CrepProgHOL width)
  | .seq first second => .append (crepSeqsHOL first) (crepSeqsHOL second)
  | program => .list [program]
termination_by program => sizeOf program
decreasing_by all_goals decreasing_trivial

private theorem mem_crepSeqsHOL_size_le {width : Nat} [NeZero width]
    (program a : CrepProgHOL width)
    (h : a ∈ appListAppend (crepSeqsHOL program)) :
    sizeOf a ≤ sizeOf program := by
  induction program using (measure (fun p : CrepProgHOL width => sizeOf p)).wf.induction
    generalizing a with
  | h program ih =>
      cases program with
      | seq first second =>
          simp only [crepSeqsHOL] at h
          have happ := (appListAppend_thm_sameType
            (crepSeqsHOL first) (crepSeqsHOL second) ([] : List (CrepProgHOL width))).1
          rw [happ] at h
          simp only [List.mem_append] at h
          rcases h with h | h
          · have hrel : WellFoundedRelation.rel first (CrepProgHOL.seq first second) := by
              change sizeOf first < sizeOf (CrepProgHOL.seq first second)
              simp only [CrepProgHOL.seq.sizeOf_spec]
              omega
            have hle := ih first hrel a h
            simp only [CrepProgHOL.seq.sizeOf_spec]
            omega
          · have hrel : WellFoundedRelation.rel second (CrepProgHOL.seq first second) := by
              change sizeOf second < sizeOf (CrepProgHOL.seq first second)
              simp only [CrepProgHOL.seq.sizeOf_spec]
              omega
            have hle := ih second hrel a h
            simp only [CrepProgHOL.seq.sizeOf_spec]
            omega
      | _ =>
          simp only [crepSeqsHOL, appListAppend, appendAux, List.append_nil,
            List.mem_singleton] at h
          subst h
          exact Nat.le_refl _

private theorem mem_crepProgSeq_size_le {width : Nat} [NeZero width]
    (first second a : CrepProgHOL width)
    (h : a ∈ appListAppend (.append (crepSeqsHOL first) (crepSeqsHOL second))) :
    sizeOf a ≤ sizeOf first + sizeOf second := by
  have happ := (appListAppend_thm_sameType (crepSeqsHOL first) (crepSeqsHOL second)
    ([] : List (CrepProgHOL width))).1
  rw [happ] at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · have := mem_crepSeqsHOL_size_le first a h
    omega
  · have := mem_crepSeqsHOL_size_le second a h
    omega

/-- HOL `crep_prog_to_display_def` (`pan_passesScript.sml:394-489`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "crep_prog_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def crepProgToDisplay {width : Nat} [NeZero width] :
    CrepProgHOL width → DisplayExpr
  | .skip => Data.emptyItem "skip"
  | .shMem mop name address =>
      let pref := match mop with
        | .load => [.string "load", .string "word"]
        | .load8 => [.string "load", .string "byte"]
        | .load16 => [.string "load", .string "word16"]
        | .load32 => [.string "load", .string "word32"]
        | .store => [.string "store", .string "word"]
        | .store8 => [.string "store", .string "byte"]
        | .store16 => [.string "store", .string "word16"]
        | .store32 => [.string "store", .string "word32"]
      .item none "shared_mem"
        (pref ++ [Data.numToDisplay name, crepExpToDisplay address])
  | .extCall f e1 e2 e3 e4 =>
      .item none "ext_call"
        [.string (Source.byteString f), Data.numToDisplay e1, Data.numToDisplay e2,
          Data.numToDisplay e3, Data.numToDisplay e4]
  | .storeGlob w e =>
      .item none "store_glob" [wordToDisplay w, crepExpToDisplay e]
  | .ite e p1 p2 =>
      .item none "if" [crepExpToDisplay e, crepProgToDisplay p1, crepProgToDisplay p2]
  | .while e p =>
      .item none "while" [crepExpToDisplay e, crepProgToDisplay p]
  | .dec n e p =>
      .item none "dec"
        [.tuple [Data.numToDisplay n, .string ":=", crepExpToDisplay e],
          crepProgToDisplay p]
  | .assign n exp =>
      .tuple [Data.numToDisplay n, .string ":=", crepExpToDisplay exp]
  | .primitive lhss pop rhss =>
      .tuple [.tuple (lhss.map Data.numToDisplay), .string ":=",
        insertEsHOL (primOpToDisplayHOL pop) (rhss.map Data.numToDisplay)]
  | .store e1 e2 =>
      .tuple [.string "mem", crepExpToDisplay e1, .string ":=", crepExpToDisplay e2]
  | .store32 e1 e2 =>
      .tuple [.string "mem", crepExpToDisplay e1, .string ":=", .string "32bit",
        crepExpToDisplay e2]
  | .storeByte e1 e2 =>
      .tuple [.string "mem", crepExpToDisplay e1, .string ":=", .string "byte",
        crepExpToDisplay e2]
  | .tick => Data.emptyItem "tick"
  | .break n => Data.itemWithNum "break" n
  | .continue n => Data.itemWithNum "continue" n
  | .return es => .item none "return" (es.map crepExpToDisplay)
  | .raise w => itemWithWord "raise" w
  | .seq prog1 prog2 =>
      Data.separateLines "seq"
        ((appListAppend (.append (crepSeqsHOL prog1) (crepSeqsHOL prog2))).attach.map
          fun entry => crepProgToDisplay entry.1)
  | .call info f args =>
      let argsDisplay := .tuple (args.map crepExpToDisplay)
      match info with
      | none =>
          .item none "tail_call" [.string (Source.byteString f), argsDisplay]
      | some ([], handler) =>
          match handler with
          | none =>
              .item none "call"
                [.string (Source.byteString f), argsDisplay, Data.emptyItem "no_handler"]
          | some (w, p) =>
              .item none "call"
                [.string (Source.byteString f), argsDisplay,
                  .item none "handler"
                    [.tuple [wordToDisplay w, crepProgToDisplay p]]]
      | some (vs, handler) =>
          match handler with
          | none =>
              .tuple [.tuple (vs.map Data.numToDisplay), .string ":=",
                .item none "call"
                  [.string (Source.byteString f), argsDisplay, Data.emptyItem "no_handler"]]
          | some (w, p) =>
              .tuple [.tuple (vs.map Data.numToDisplay), .string ":=",
                .item none "call"
                  [.string (Source.byteString f), argsDisplay,
                    .item none "handler"
                      [.tuple [wordToDisplay w, crepProgToDisplay p]]]]
termination_by program => sizeOf program
decreasing_by
  all_goals simp_wf
  all_goals
    first
      | decreasing_trivial
      | (have hle := mem_crepProgSeq_size_le _ _ entry.1 entry.2
         omega)

/-- HOL `crep_fun_to_display_def` (`pan_passesScript.sml:492-499`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "crep_fun_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def crepFunToDisplay {width : Nat} [NeZero width]
    (entry : MlS × List Nat × CrepProgHOL width) : DisplayExpr :=
  .tuple [.string "func", .string (Source.byteString entry.1),
    .tuple (entry.2.1.map Data.numToDisplay),
    crepProgToDisplay entry.2.2]

/-- HOL `crep_to_strs_def` (`pan_passesScript.sml:500-505`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "crep_to_strs_def"
  (str_tree_as_strings)]
def crepToStrs {width : Nat} [NeZero width]
    (functions : List (MlS × List Nat × CrepProgHOL width)) : List String :=
  mapAppendDisplayStrings
    (fun entry => displayStrTreeToStrings "\n\n"
      (displayToStrTree (crepFunToDisplay entry))) functions

/-- HOL `loop_seqs_def` (`pan_passesScript.sml:532-536`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "loop_seqs_def"
  (words_as_type_indexed_bitvec)]
def loopSeqsHOL {width : Nat} [NeZero width] :
    HolLoopProg width → AppList (HolLoopProg width)
  | .seq first second => .append (loopSeqsHOL first) (loopSeqsHOL second)
  | program => .list [program]
termination_by program => sizeOf program
decreasing_by all_goals decreasing_trivial

private theorem mem_loopSeqsHOL_size_le {width : Nat} [NeZero width]
    (program a : HolLoopProg width)
    (h : a ∈ appListAppend (loopSeqsHOL program)) :
    sizeOf a ≤ sizeOf program := by
  induction program using (measure (fun p : HolLoopProg width => sizeOf p)).wf.induction
    generalizing a with
  | h program ih =>
      cases program with
      | seq first second =>
          simp only [loopSeqsHOL] at h
          have happ := (appListAppend_thm_sameType
            (loopSeqsHOL first) (loopSeqsHOL second) ([] : List (HolLoopProg width))).1
          rw [happ] at h
          simp only [List.mem_append] at h
          rcases h with h | h
          · have hrel : WellFoundedRelation.rel first (HolLoopProg.seq first second) := by
              change sizeOf first < sizeOf (HolLoopProg.seq first second)
              simp only [HolLoopProg.seq.sizeOf_spec]
              omega
            have hle := ih first hrel a h
            simp only [HolLoopProg.seq.sizeOf_spec]
            omega
          · have hrel : WellFoundedRelation.rel second (HolLoopProg.seq first second) := by
              change sizeOf second < sizeOf (HolLoopProg.seq first second)
              simp only [HolLoopProg.seq.sizeOf_spec]
              omega
            have hle := ih second hrel a h
            simp only [HolLoopProg.seq.sizeOf_spec]
            omega
      | _ =>
          simp only [loopSeqsHOL, appListAppend, appendAux, List.append_nil,
            List.mem_singleton] at h
          subst h
          exact Nat.le_refl _

private theorem mem_loopProgSeq_size_le {width : Nat} [NeZero width]
    (first second a : HolLoopProg width)
    (h : a ∈ appListAppend (.append (loopSeqsHOL first) (loopSeqsHOL second))) :
    sizeOf a ≤ sizeOf first + sizeOf second := by
  have happ := (appListAppend_thm_sameType (loopSeqsHOL first) (loopSeqsHOL second)
    ([] : List (HolLoopProg width))).1
  rw [happ] at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · have := mem_loopSeqsHOL_size_le first a h
    omega
  · have := mem_loopSeqsHOL_size_le second a h
    omega

def loopRegImmDisplay {width : Nat} [NeZero width]
    (reg : RegImm (BitVec width)) : DisplayExpr :=
  match reg with
  | .reg r => Asm.asmRegImmToDisplay (Flapjack.WordRegImm.reg (α := BitVec width) r)
  | .imm w => Asm.asmRegImmToDisplay (Flapjack.WordRegImm.imm (α := BitVec width) w)

def loopTargetDisplay (names : Spt MlString) : Option Nat → DisplayExpr
  | none => Data.emptyItem "none"
  | some n => .item none "some" [.string (Clos.attachName names (some n))]

/-- HOL `loop_prog_to_display_def` (`pan_passesScript.sml:549-631`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "loop_prog_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def loopProgToDisplay {width : Nat} [NeZero width] (names : Spt MlString) :
    HolLoopProg width → DisplayExpr
  | .skip => Data.emptyItem "skip"
  | .arith a =>
      match a with
      | .longMul n1 n2 n3 n4 =>
          Data.itemWithNums "long_mul" [n1, n2, n3, n4]
      | .longDiv n1 n2 n3 n4 n5 =>
          Data.itemWithNums "long_div" [n1, n2, n3, n4, n5]
      | .div n1 n2 n3 => Data.itemWithNums "div" [n1, n2, n3]
  | .assign n exp =>
      .tuple [Data.numToDisplay n, .string ":=", loopExpToDisplay exp]
  | .primitive lhss pop rhss =>
      .tuple [.tuple (lhss.map Data.numToDisplay), .string ":=",
        insertEsHOL (primOpToDisplayHOL pop) (rhss.map Data.numToDisplay)]
  | .setGlobal w exp =>
      .item none "set_global" [wordToDisplay w, loopExpToDisplay exp]
  | .seq prog1 prog2 =>
      Data.separateLines "seq"
        ((appListAppend (.append (loopSeqsHOL prog1) (loopSeqsHOL prog2))).attach.map
          fun entry => loopProgToDisplay names entry.1)
  | .ffi nm n1 n2 n3 n4 ms =>
      .item none "ffi"
        (.string (Source.byteString nm) ::
          ((List.map Data.numToDisplay [n1, n2, n3, n4]) ++
            [Data.numSetToDisplay ms]))
  | .raise n => Data.itemWithNum "raise" n
  | .return ns => Data.itemWithNums "return" ns
  | .tick => Data.emptyItem "tick"
  | .break n => Data.itemWithNum "break" n
  | .continue n => Data.itemWithNum "continue" n
  | .fail => Data.emptyItem "fail"
  | .load32 n1 n2 => Data.itemWithNums "load_32" [n1, n2]
  | .loadByte n1 n2 => Data.itemWithNums "load_byte" [n1, n2]
  | .store32 n1 n2 => Data.itemWithNums "store_32" [n1, n2]
  | .storeByte n1 n2 => Data.itemWithNums "store_byte" [n1, n2]
  | .locValue n1 n2 =>
      .item none "loc_value"
        [.string (Clos.attachName names (some n1)), Data.numToDisplay n2]
  | .shMem mop n e =>
      .tuple [.string "share_mem", Asm.asmMemOpToDisplay mop,
        Data.numToDisplay n, loopExpToDisplay e]
  | .ite cmp n reg p1 p2 ms =>
      .item none "if"
        [.tuple [Asm.asmCmpToDisplay cmp, Data.numToDisplay n,
            loopRegImmDisplay reg],
          loopProgToDisplay names p1, loopProgToDisplay names p2,
          Data.numSetToDisplay ms]
  | .loop ms1 p ms2 =>
      .item none "loop"
        [Data.numSetToDisplay ms1, loopProgToDisplay names p,
          Data.numSetToDisplay ms2]
  | .mark p => .item none "mark" [loopProgToDisplay names p]
  | .store exp n =>
      .tuple [.string "mem", loopExpToDisplay exp, .string ":=",
        Data.numToDisplay n]
  | .call returns target arguments handler =>
      match returns with
      | none =>
          .item none "tail_call"
            [loopTargetDisplay names target,
              .tuple (arguments.map Data.numToDisplay)]
      | some (destinations, live) =>
          match handler with
          | none =>
              .tuple [.tuple (destinations.map Data.numToDisplay), .string ":=",
                .item none "call"
                  [loopTargetDisplay names target,
                    .tuple (arguments.map Data.numToDisplay),
                    Data.numSetToDisplay live, Data.emptyItem "no_handler"]]
          | some (n1, p1, p2, ms) =>
              .tuple [.tuple (destinations.map Data.numToDisplay), .string ":=",
                .item none "call"
                  [loopTargetDisplay names target,
                    .tuple (arguments.map Data.numToDisplay),
                    Data.numSetToDisplay live,
                    .item none "handler"
                      [.tuple [Data.numToDisplay n1,
                        loopProgToDisplay names p1, loopProgToDisplay names p2,
                        Data.numSetToDisplay ms]]]]
termination_by program => sizeOf program
decreasing_by
  all_goals simp_wf
  all_goals
    first
      | decreasing_trivial
      | (have hle := mem_loopProgSeq_size_le _ _ entry.1 entry.2
         omega)

/-- HOL `loop_fun_to_display_def` (`pan_passesScript.sml:646-652`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "loop_fun_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def loopFunToDisplay {width : Nat} [NeZero width] (names : Spt MlString)
    (entry : Nat × List Nat × HolLoopProg width) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some entry.1)),
    .tuple (entry.2.1.map Data.numToDisplay),
    loopProgToDisplay names entry.2.2]

/-- HOL `loop_to_strs_def` (`pan_passesScript.sml:654-658`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "loop_to_strs_def"
  (str_tree_as_strings)]
def loopToStrs {width : Nat} [NeZero width] (names : Spt MlString)
    (functions : List (Nat × List Nat × HolLoopProg width)) : List String :=
  mapAppendDisplayStrings
    (fun entry => displayStrTreeToStrings "\n\n"
      (displayToStrTree (loopFunToDisplay names entry))) functions

private theorem mem_panProgSeq_size_le {width : Nat} [NeZero width]
    (first second a : ProgHOL width)
    (h : a ∈ appListAppend (.append (panSeqsHOL first) (panSeqsHOL second))) :
    sizeOf a ≤ sizeOf first + sizeOf second := by
  have happ := (appListAppend_thm_sameType (panSeqsHOL first) (panSeqsHOL second)
    ([] : List (ProgHOL width))).1
  rw [happ] at h
  simp only [List.mem_append] at h
  rcases h with h | h
  · have := mem_panSeqsHOL_size_le first a h
    omega
  · have := mem_panSeqsHOL_size_le second a h
    omega

/-- HOL `pan_prog_to_display_def` (`pan_passesScript.sml:203-305`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "pan_prog_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def panProgToDisplay {width : Nat} [NeZero width] : ProgHOL width → DisplayExpr
  | .skip => Data.emptyItem "skip"
  | .shMemLoad s vk v e =>
      .item none "shared_mem_load"
        [opSizeToDisplayHOL s, .string (Source.byteString (varKindToStrHOL vk)),
          .string (Source.byteString v), panExpToDisplay e]
  | .shMemStore s e1 e2 =>
      .item none "shared_mem_store"
        [opSizeToDisplayHOL s, panExpToDisplay e1, panExpToDisplay e2]
  | .extCall f e1 e2 e3 e4 =>
      .item none "ext_call"
        [.string (Source.byteString f), panExpToDisplay e1, panExpToDisplay e2,
          panExpToDisplay e3, panExpToDisplay e4]
  | .ite e p1 p2 =>
      .item none "if" [panExpToDisplay e, panProgToDisplay p1, panProgToDisplay p2]
  | .while e p =>
      .item none "while" [panExpToDisplay e, panProgToDisplay p]
  | .dec n shape e p =>
      .item none "dec"
        [.tuple [.string "local", .string (Source.byteString (shapeToStrHOL shape)),
          .string (Source.byteString n), .string ":=", panExpToDisplay e],
          panProgToDisplay p]
  | .assign vk n exp =>
      .tuple [.string (Source.byteString (varKindToStrHOL vk)),
        .string (Source.byteString n), .string ":=", panExpToDisplay exp]
  | .primitive v pop es =>
      .tuple [.string (Source.byteString v), .string ":=",
        insertEsHOL (primOpToDisplayHOL pop) (es.map panExpToDisplay)]
  | .store e1 e2 =>
      .tuple [.string "mem", panExpToDisplay e1, .string ":=", panExpToDisplay e2]
  | .store32 e1 e2 =>
      .tuple [.string "mem", panExpToDisplay e1, .string ":=", .string "32bit",
        panExpToDisplay e2]
  | .storeByte e1 e2 =>
      .tuple [.string "mem", panExpToDisplay e1, .string ":=", .string "byte",
        panExpToDisplay e2]
  | .annot k str =>
      .item none "annot"
        [.string (Source.byteString (escapeStr k)),
          .string (Source.byteString (escapeStr str))]
  | .tick => Data.emptyItem "tick"
  | .break => Data.emptyItem "break"
  | .continue => Data.emptyItem "continue"
  | .return e => .item none "return" [panExpToDisplay e]
  | .raise n e =>
      .item none "raise" [.string (Source.byteString n), panExpToDisplay e]
  | .seq prog1 prog2 =>
      Data.separateLines "seq"
        ((appListAppend (.append (panSeqsHOL prog1) (panSeqsHOL prog2))).attach.map
          fun entry => panProgToDisplay entry.1)
  | .call info f args =>
      match info with
      | none =>
          .item none "tail_call"
            [.string (Source.byteString f), .tuple (args.map panExpToDisplay)]
      | some (none, handler) =>
          match handler with
          | none =>
              .item none "call"
                [.string (Source.byteString f), .tuple (args.map panExpToDisplay),
                  Data.emptyItem "no_handler"]
          | some (v1, v2, p) =>
              .item none "call"
                [.string (Source.byteString f), .tuple (args.map panExpToDisplay),
                  .item none "handler"
                    [.tuple [.string (Source.byteString v1),
                      .string (Source.byteString v2), panProgToDisplay p]]]
      | some (some (_vk, v), handler) =>
          match handler with
          | none =>
              .tuple [.string (Source.byteString v), .string ":=",
                .item none "call"
                  [.string (Source.byteString f), .tuple (args.map panExpToDisplay),
                    Data.emptyItem "no_handler"]]
          | some (v1, v2, p) =>
              .tuple [.string (Source.byteString v), .string ":=",
                .item none "call"
                  [.string (Source.byteString f), .tuple (args.map panExpToDisplay),
                    .item none "handler"
                      [.tuple [.string (Source.byteString v1),
                        .string (Source.byteString v2), panProgToDisplay p]]]]
  | .decCall v shape f args p =>
      .item none "dec"
        [.tuple [.string (Source.byteString (shapeToStrHOL shape)),
          .string (Source.byteString v), .string ":=",
          .item none "call"
            [.string (Source.byteString f), .tuple (args.map panExpToDisplay)]],
          panProgToDisplay p]
termination_by program => sizeOf program
decreasing_by
  all_goals simp_wf
  all_goals
    first
      | decreasing_trivial
      | (have hle := mem_panProgSeq_size_le _ _ entry.1 entry.2
         omega)

/-- HOL `pan_fun_to_display_def` (`pan_passesScript.sml:307-334`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "pan_fun_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])
  (words_as_type_indexed_bitvec)]
def panFunToDisplay {width : Nat} [NeZero width] :
    DeclHOL width → DisplayExpr
  | .function declaration =>
      .tuple [.string "func",
        .string (Source.byteString (shapeToStrHOL declaration.returnShape)),
        .string (Source.byteString declaration.name),
        .tuple (declaration.params.map fun entry =>
          .tuple [.string (Source.byteString entry.1), .string ":",
            .string (Source.byteString (shapeToStrHOL entry.2))]),
        panProgToDisplay declaration.body]
  | .decl shape name expression =>
      .tuple [.string "global",
        .string (Source.byteString (shapeToStrHOL shape)),
        .string (Source.byteString name), .string ":=",
        panExpToDisplay expression]
  | .name name fields =>
      .tuple [.string "struct", .string (Source.byteString name),
        .tuple (fields.map fun entry =>
          .tuple [.string (Source.byteString entry.1), .string ":",
            .string (Source.byteString (shapeToStrHOL entry.2))])]
  | .exnDecl exception shape =>
      .tuple [.string "exception", .string (Source.byteString exception),
        .string ":", .string (Source.byteString (shapeToStrHOL shape))]

/-- HOL `pan_to_strs_def` (`pan_passesScript.sml:336-346`). -/
@[hol "cakeml/pancake/pan_passesScript.sml" "pan_to_strs_def"
  (str_tree_as_strings)]
def panToStrs {width : Nat} [NeZero width] (declarations : List (DeclHOL width)) :
    List String :=
  mapAppendDisplayStrings
    (fun declaration => displayStrTreeToStrings "\n\n"
      (displayToStrTree (panFunToDisplay declaration))) declarations

private theorem ranged_item {name : String} (hname : NameRanged name)
    {children : List DisplayExpr}
    (hchildren : ∀ child ∈ children, DisplayExprRanged child) :
    DisplayExprRanged (.item none name children) := by
  simp only [DisplayExprRanged]
  exact ⟨hname, hchildren⟩

private theorem ranged_string {value : String} (h : NameRanged value) :
    DisplayExprRanged (.string value) := by
  simpa only [DisplayExprRanged] using h

private theorem ranged_item₁ {name : String} (hname : NameRanged name)
    {a : DisplayExpr} (ha : DisplayExprRanged a) :
    DisplayExprRanged (.item none name [a]) := by
  refine ranged_item hname ?_
  intro child hchild
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact ha

private theorem ranged_item₂ {name : String} (hname : NameRanged name)
    {a b : DisplayExpr} (ha : DisplayExprRanged a) (hb : DisplayExprRanged b) :
    DisplayExprRanged (.item none name [a, b]) := by
  refine ranged_item hname ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact hb

private theorem ranged_item₃ {name : String} (hname : NameRanged name)
    {a b c : DisplayExpr} (ha : DisplayExprRanged a) (hb : DisplayExprRanged b)
    (hc : DisplayExprRanged c) :
    DisplayExprRanged (.item none name [a, b, c]) := by
  refine ranged_item hname ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hb
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact hc

private theorem ranged_item₄ {name : String} (hname : NameRanged name)
    {a b c d : DisplayExpr} (ha : DisplayExprRanged a) (hb : DisplayExprRanged b)
    (hc : DisplayExprRanged c) (hd : DisplayExprRanged d) :
    DisplayExprRanged (.item none name [a, b, c, d]) := by
  refine ranged_item hname ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hb
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hc
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact hd

private theorem ranged_item₅ {name : String} (hname : NameRanged name)
    {a b c d e : DisplayExpr} (ha : DisplayExprRanged a) (hb : DisplayExprRanged b)
    (hc : DisplayExprRanged c) (hd : DisplayExprRanged d) (he : DisplayExprRanged e) :
    DisplayExprRanged (.item none name [a, b, c, d, e]) := by
  refine ranged_item hname ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hb
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hc
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hd
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact he

private theorem ranged_tuple {children : List DisplayExpr}
    (h : ∀ child ∈ children, DisplayExprRanged child) :
    DisplayExprRanged (.tuple children) := by
  simpa only [DisplayExprRanged] using h

private theorem ranged_tuple₂ {a b : DisplayExpr}
    (ha : DisplayExprRanged a) (hb : DisplayExprRanged b) :
    DisplayExprRanged (.tuple [a, b]) := by
  refine ranged_tuple ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact hb

private theorem ranged_list {children : List DisplayExpr}
    (h : ∀ child ∈ children, DisplayExprRanged child) :
    DisplayExprRanged (.list children) := by
  simpa only [DisplayExprRanged] using h

private theorem ranged_tuple3 {a b c : DisplayExpr}
    (ha : DisplayExprRanged a) (hb : DisplayExprRanged b)
    (hc : DisplayExprRanged c) : DisplayExprRanged (.tuple [a, b, c]) := by
  refine ranged_tuple ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hb
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact hc

private theorem ranged_tuple4 {a b c d : DisplayExpr}
    (ha : DisplayExprRanged a) (hb : DisplayExprRanged b)
    (hc : DisplayExprRanged c) (hd : DisplayExprRanged d) :
    DisplayExprRanged (.tuple [a, b, c, d]) := by
  refine ranged_tuple ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hb
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hc
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact hd

private theorem ranged_tuple5 {a b c d e : DisplayExpr}
    (ha : DisplayExprRanged a) (hb : DisplayExprRanged b)
    (hc : DisplayExprRanged c) (hd : DisplayExprRanged d)
    (he : DisplayExprRanged e) :
    DisplayExprRanged (.tuple [a, b, c, d, e]) := by
  refine ranged_tuple ?_
  intro child hchild
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact ha
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hb
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hc
  rcases List.mem_cons.mp hchild with rfl | hchild
  · exact hd
  rw [List.mem_singleton] at hchild
  rw [hchild]
  exact he

private theorem ranged_mem_map {α : Type} (f : α → DisplayExpr) (xs : List α)
    (hf : ∀ x ∈ xs, DisplayExprRanged (f x)) :
    ∀ child ∈ xs.map f, DisplayExprRanged child := by
  intro child hchild
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hchild
  exact hf x hx

private theorem ranged_num (n : Nat) : DisplayExprRanged (Data.numToDisplay n) :=
  Data.holMlStringWitness_numToDisplay n

private theorem ranged_word {α : Type} [CakeDisplayWord α] (v : α) :
    DisplayExprRanged (wordToDisplay v) :=
  holMlStringWitness_wordToDisplay v

private theorem ranged_mono {α : Type} (f : α → DisplayExpr)
    (hf : ∀ x, DisplayExprRanged (f x)) : ∀ x, DisplayExprRanged (f x) := hf

theorem holMlStringWitness_opSizeToDisplayHOL (s : OpSize) :
    DisplayExprRanged (opSizeToDisplayHOL s) := by
  cases s
  all_goals
    simp only [opSizeToDisplayHOL, Data.emptyItem, DisplayExprRanged,
      Flapjack.Pancake.PanLang.NameRanged]
    decide

theorem holMlStringWitness_primOpToDisplayHOL (p : PrimOp) :
    DisplayExprRanged (primOpToDisplayHOL p) := by
  cases p
  simp only [primOpToDisplayHOL, Data.emptyItem, DisplayExprRanged,
    Flapjack.Pancake.PanLang.NameRanged]
  decide

theorem holMlStringWitness_insertEsHOL (value : DisplayExpr)
    (children : List DisplayExpr) (hvalue : DisplayExprRanged value)
    (hchildren : ∀ child ∈ children, DisplayExprRanged child) :
    DisplayExprRanged (insertEsHOL value children) := by
  cases value with
  | string name =>
      simp only [DisplayExprRanged] at hvalue
      exact ranged_item hvalue hchildren
  | item _ _ _ => exact hvalue
  | tuple _ => exact hvalue
  | list _ => exact hvalue

theorem holMlStringWitness_panExpToDisplay {width : Nat} [NeZero width]
    (expression : ExpHOL width) :
    DisplayExprRanged (panExpToDisplay expression) := by
  refine ExpHOL.rec
    (motive_1 := fun e => DisplayExprRanged (panExpToDisplay e))
    (motive_2 := fun xs => ∀ e ∈ xs, DisplayExprRanged (panExpToDisplay e))
    (motive_3 := fun fields => ∀ entry ∈ fields,
      DisplayExprRanged (.tuple [.string (Source.byteString entry.1), .string ":=",
        panExpToDisplay entry.2]))
    (motive_4 := fun entry =>
      DisplayExprRanged (.tuple [.string (Source.byteString entry.1), .string ":=",
        panExpToDisplay entry.2])) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ expression
  · intro value
    simp only [panExpToDisplay]
    exact holMlStringWitness_itemWithWord "Const" value (by decide)
  · intro kind name
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_string (Source.nameRanged_byteString (varKindToStrHOL kind))
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ranged_string (Source.nameRanged_byteString name))
  · intro fields ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (ranged_mem_map panExpToDisplay fields ih)
  · intro index value ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_num index
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro name fields ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_string (Source.nameRanged_byteString name)
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
      exact ih entry hentry)
  · intro name value ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_string (Source.nameRanged_byteString name)
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro shape address ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_string (Source.nameRanged_byteString (shapeToStrHOL shape))
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro address ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro address ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro operator args ih
    simp only [panExpToDisplay]
    exact holMlStringWitness_insertEsHOL _ _ (Asm.holMlStringWitness_asmBinopToDisplay operator)
      (ranged_mem_map panExpToDisplay args ih)
  · intro operator args ih
    simp only [panExpToDisplay]
    exact ranged_item (by decide) (ranged_mem_map panExpToDisplay args ih)
  · intro operator left right ihLeft ihRight
    simp only [panExpToDisplay]
    exact holMlStringWitness_insertEsHOL _ _ (Asm.holMlStringWitness_asmCmpToDisplay operator) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ihLeft
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ihRight)
  · intro operator left right ihLeft ihRight
    simp only [panExpToDisplay]
    exact holMlStringWitness_insertEsHOL _ _
      (Source.holMlStringWitness_shiftToDisplay operator) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ihLeft
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ihRight)
  · simp only [panExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · simp only [panExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · simp only [panExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · intro e he
    simp at he
  · intro head tail ihHead ihTail e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ihHead
    · exact ihTail e he
  · intro entry hentry
    simp at hentry
  · intro head tail ihHead ihTail entry hentry
    rcases List.mem_cons.mp hentry with rfl | hentry
    · exact ihHead
    · exact ihTail entry hentry
  · intro fst snd ih
    exact ranged_tuple3
      (ranged_string (Source.nameRanged_byteString fst))
      (ranged_string (by decide : NameRanged ":=")) ih

theorem holMlStringWitness_crepExpToDisplay {width : Nat} [NeZero width]
    (expression : CrepExpHOL width) :
    DisplayExprRanged (crepExpToDisplay expression) := by
  refine CrepExpHOL.rec
    (motive_1 := fun e => DisplayExprRanged (crepExpToDisplay e))
    (motive_2 := fun xs => ∀ e ∈ xs, DisplayExprRanged (crepExpToDisplay e))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ expression
  · intro value
    simp only [crepExpToDisplay]
    exact holMlStringWitness_itemWithWord "Const" value (by decide)
  · intro name
    simp only [crepExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ranged_num name)
  · intro address ih
    simp only [crepExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro address ih
    simp only [crepExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro address ih
    simp only [crepExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro address
    simp only [crepExpToDisplay]
    exact holMlStringWitness_itemWithWord "LoadGlob" address (by decide)
  · intro operator args ih
    simp only [crepExpToDisplay]
    exact holMlStringWitness_insertEsHOL _ _
      (Asm.holMlStringWitness_asmBinopToDisplay operator)
      (ranged_mem_map crepExpToDisplay args ih)
  · intro operator args ih
    simp only [crepExpToDisplay]
    exact ranged_item (by decide) (ranged_mem_map crepExpToDisplay args ih)
  · intro operator left right ihLeft ihRight
    simp only [crepExpToDisplay]
    exact holMlStringWitness_insertEsHOL _ _
      (Asm.holMlStringWitness_asmCmpToDisplay operator) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ihLeft
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ihRight)
  · intro operator left right ihLeft ihRight
    simp only [crepExpToDisplay]
    exact holMlStringWitness_insertEsHOL _ _
      (Source.holMlStringWitness_shiftToDisplay operator) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ihLeft
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ihRight)
  · simp only [crepExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · simp only [crepExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · intro e he
    simp at he
  · intro head tail ihHead ihTail e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ihHead
    · exact ihTail e he

theorem holMlStringWitness_crepProgToDisplay {width : Nat} [NeZero width]
    (program : CrepProgHOL width) :
    DisplayExprRanged (crepProgToDisplay program) := by
  induction program using crepProgToDisplay.induct with
  | case1 =>
      simp only [crepProgToDisplay, Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case2 mop name address =>
      cases mop
      all_goals
        simp only [crepProgToDisplay]
        refine ranged_item (by decide) ?_
        intro child hc
        simp at hc
        rcases hc with rfl | rfl | rfl | rfl
        all_goals
          first
            | exact ranged_string (by decide)
            | exact ranged_num name
            | exact holMlStringWitness_crepExpToDisplay address
  | case3 f e1 e2 e3 e4 =>
      simp only [crepProgToDisplay]
      refine ranged_item (by decide) ?_
      intro child hc
      simp at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact ranged_string (Source.nameRanged_byteString f)
      · exact ranged_num e1
      · exact ranged_num e2
      · exact ranged_num e3
      · exact ranged_num e4
  | case4 w e =>
      simp only [crepProgToDisplay]
      exact ranged_item₂ (by decide : NameRanged "store_glob")
        (ranged_word w) (holMlStringWitness_crepExpToDisplay e)
  | case5 e p1 p2 ih1 ih2 =>
      simp only [crepProgToDisplay]
      exact ranged_item₃ (by decide : NameRanged "if")
        (holMlStringWitness_crepExpToDisplay e) ih1 ih2
  | case6 e p ih =>
      simp only [crepProgToDisplay]
      exact ranged_item₂ (by decide : NameRanged "while")
        (holMlStringWitness_crepExpToDisplay e) ih
  | case7 n e p ih =>
      simp only [crepProgToDisplay]
      refine ranged_item (by decide) ?_
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_tuple3 (ranged_num n)
          (ranged_string (by decide : NameRanged ":="))
          (holMlStringWitness_crepExpToDisplay e)
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih
  | case8 n exp =>
      simp only [crepProgToDisplay]
      exact ranged_tuple3 (ranged_num n)
        (ranged_string (by decide : NameRanged ":="))
        (holMlStringWitness_crepExpToDisplay exp)
  | case9 lhss pop rhss =>
      simp only [crepProgToDisplay]
      have hnums : DisplayExprRanged (.tuple (lhss.map Data.numToDisplay)) :=
        ranged_tuple (ranged_mem_map Data.numToDisplay lhss (fun n _ => ranged_num n))
      have hins := holMlStringWitness_insertEsHOL (primOpToDisplayHOL pop)
        (rhss.map Data.numToDisplay) (holMlStringWitness_primOpToDisplayHOL pop)
        (ranged_mem_map Data.numToDisplay rhss (fun n _ => ranged_num n))
      exact ranged_tuple3 hnums (ranged_string (by decide : NameRanged ":=")) hins
  | case10 e1 e2 =>
      simp only [crepProgToDisplay]
      exact ranged_tuple4 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_crepExpToDisplay e1)
        (ranged_string (by decide : NameRanged ":="))
        (holMlStringWitness_crepExpToDisplay e2)
  | case11 e1 e2 =>
      simp only [crepProgToDisplay]
      exact ranged_tuple5 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_crepExpToDisplay e1)
        (ranged_string (by decide : NameRanged ":="))
        (ranged_string (by decide : NameRanged "32bit"))
        (holMlStringWitness_crepExpToDisplay e2)
  | case12 e1 e2 =>
      simp only [crepProgToDisplay]
      exact ranged_tuple5 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_crepExpToDisplay e1)
        (ranged_string (by decide : NameRanged ":="))
        (ranged_string (by decide : NameRanged "byte"))
        (holMlStringWitness_crepExpToDisplay e2)
  | case13 =>
      simp only [crepProgToDisplay, Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case14 n =>
      simp only [crepProgToDisplay]
      exact Data.holMlStringWitness_itemWithNum "break" n (by decide)
  | case15 n =>
      simp only [crepProgToDisplay]
      exact Data.holMlStringWitness_itemWithNum "continue" n (by decide)
  | case16 es =>
      simp only [crepProgToDisplay]
      exact ranged_item (by decide)
        (ranged_mem_map crepExpToDisplay es (fun e _ => holMlStringWitness_crepExpToDisplay e))
  | case17 w =>
      simp only [crepProgToDisplay]
      exact holMlStringWitness_itemWithWord "raise" w (by decide)
  | case18 prog1 prog2 ih =>
      simp only [crepProgToDisplay]
      refine ranged_list ?_
      intro child hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [DisplayExprRanged]
        decide
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
      exact ih entry
  | case19 f args =>
      simp only [crepProgToDisplay]
      have hargs := ranged_tuple (ranged_mem_map crepExpToDisplay args
        (fun e _ => holMlStringWitness_crepExpToDisplay e))
      exact ranged_item₂ (by decide : NameRanged "tail_call")
        (ranged_string (Source.nameRanged_byteString f)) hargs
  | case20 f args =>
      simp only [crepProgToDisplay]
      have hargs := ranged_tuple (ranged_mem_map crepExpToDisplay args
        (fun e _ => holMlStringWitness_crepExpToDisplay e))
      have hnone : DisplayExprRanged (Data.emptyItem "no_handler") := by
        simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
        decide
      exact ranged_item₃ (by decide : NameRanged "call")
        (ranged_string (Source.nameRanged_byteString f)) hargs hnone
  | case21 f args w p ih =>
      simp only [crepProgToDisplay]
      have hargs := ranged_tuple (ranged_mem_map crepExpToDisplay args
        (fun e _ => holMlStringWitness_crepExpToDisplay e))
      have hhandler : DisplayExprRanged (.item none "handler"
          [.tuple [wordToDisplay w, crepProgToDisplay p]]) :=
        ranged_item₁ (by decide : NameRanged "handler")
          (ranged_tuple₂ (ranged_word w) ih)
      exact ranged_item₃ (by decide : NameRanged "call")
        (ranged_string (Source.nameRanged_byteString f)) hargs hhandler
  | case22 f args vs hne =>
      simp only [crepProgToDisplay]
      have hnums : DisplayExprRanged (.tuple (vs.map Data.numToDisplay)) :=
        ranged_tuple (ranged_mem_map Data.numToDisplay vs (fun n _ => ranged_num n))
      have hargs := ranged_tuple (ranged_mem_map crepExpToDisplay args
        (fun e _ => holMlStringWitness_crepExpToDisplay e))
      have hcall : DisplayExprRanged (.item none "call"
          [.string (Source.byteString f), .tuple (args.map crepExpToDisplay),
            Data.emptyItem "no_handler"]) := by
        have hnone : DisplayExprRanged (Data.emptyItem "no_handler") := by
          simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
          decide
        exact ranged_item₃ (by decide : NameRanged "call")
          (ranged_string (Source.nameRanged_byteString f)) hargs hnone
      exact ranged_tuple3 hnums (ranged_string (by decide : NameRanged ":=")) hcall
  | case23 f args vs hne w p ih =>
      simp only [crepProgToDisplay]
      have hnums : DisplayExprRanged (.tuple (vs.map Data.numToDisplay)) :=
        ranged_tuple (ranged_mem_map Data.numToDisplay vs (fun n _ => ranged_num n))
      have hargs := ranged_tuple (ranged_mem_map crepExpToDisplay args
        (fun e _ => holMlStringWitness_crepExpToDisplay e))
      have hhandler : DisplayExprRanged (.item none "handler"
          [.tuple [wordToDisplay w, crepProgToDisplay p]]) :=
        ranged_item₁ (by decide : NameRanged "handler")
          (ranged_tuple₂ (ranged_word w) ih)
      have hcall : DisplayExprRanged (.item none "call"
          [.string (Source.byteString f), .tuple (args.map crepExpToDisplay),
            .item none "handler" [.tuple [wordToDisplay w, crepProgToDisplay p]]]) :=
        ranged_item₃ (by decide : NameRanged "call")
          (ranged_string (Source.nameRanged_byteString f)) hargs hhandler
      exact ranged_tuple3 hnums (ranged_string (by decide : NameRanged ":=")) hcall

theorem holMlStringWitness_loopExpToDisplay {width : Nat} [NeZero width]
    (expression : HolLoopExp width) :
    DisplayExprRanged (loopExpToDisplay expression) := by
  refine HolLoopExp.rec
    (motive_1 := fun e => DisplayExprRanged (loopExpToDisplay e))
    (motive_2 := fun xs => ∀ e ∈ xs, DisplayExprRanged (loopExpToDisplay e))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ expression
  · intro value
    simp only [loopExpToDisplay]
    exact holMlStringWitness_itemWithWord "Const" value (by decide)
  · intro name
    simp only [loopExpToDisplay]
    exact Data.holMlStringWitness_itemWithNum "Var" name (by decide)
  · intro address
    simp only [loopExpToDisplay]
    exact holMlStringWitness_itemWithWord "Lookup" address (by decide)
  · intro address ih
    simp only [loopExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ih)
  · intro operator args ih
    simp only [loopExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Asm.holMlStringWitness_asmBinopToDisplay operator
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
      exact ih entry hentry)
  · intro operator left right ihLeft ihRight
    simp only [loopExpToDisplay]
    exact ranged_item (by decide) (by
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact Source.holMlStringWitness_shiftToDisplay operator
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ihLeft
      rw [List.mem_singleton] at hc
      rw [hc]
      exact ihRight)
  · simp only [loopExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · simp only [loopExpToDisplay]
    exact ranged_item (by decide) (by simp)
  · intro e he
    simp at he
  · intro head tail ihHead ihTail e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ihHead
    · exact ihTail e he

private theorem ranged_loopRegImm {width : Nat} [NeZero width]
    (reg : RegImm (BitVec width)) :
    DisplayExprRanged (loopRegImmDisplay reg) := by
  cases reg with
  | reg r =>
      exact Asm.holMlStringWitness_asmRegImmToDisplay
        (Flapjack.WordRegImm.reg (α := BitVec width) r)
  | imm w =>
      exact Asm.holMlStringWitness_asmRegImmToDisplay
        (Flapjack.WordRegImm.imm (α := BitVec width) w)

private theorem ranged_loopTarget (names : Spt MlString)
    (target : Option Nat) :
    DisplayExprRanged (loopTargetDisplay names target) := by
  cases target with
  | none =>
      simp only [loopTargetDisplay, Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | some n =>
      simp only [loopTargetDisplay]
      exact ranged_item₁ (by decide : NameRanged "some")
        (ranged_string (Clos.holMlStringWitness_attachName names (some n)))

theorem holMlStringWitness_loopProgToDisplay {width : Nat} [NeZero width]
    (names : Spt MlString) (program : HolLoopProg width) :
    DisplayExprRanged (loopProgToDisplay names program) := by
  fun_induction loopProgToDisplay names program with
  | case1 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case2 n1 n2 n3 n4 =>
      exact Data.holMlStringWitness_itemWithNums "long_mul" [n1, n2, n3, n4] (by decide)
  | case3 n1 n2 n3 n4 n5 =>
      exact Data.holMlStringWitness_itemWithNums "long_div" [n1, n2, n3, n4, n5] (by decide)
  | case4 n1 n2 n3 =>
      exact Data.holMlStringWitness_itemWithNums "div" [n1, n2, n3] (by decide)
  | case5 n exp =>
      exact ranged_tuple3 (ranged_num n) (ranged_string (by decide : NameRanged ":="))
        (holMlStringWitness_loopExpToDisplay exp)
  | case6 lhss pop rhss =>
      have hnums : DisplayExprRanged (.tuple (lhss.map Data.numToDisplay)) :=
        ranged_tuple (ranged_mem_map Data.numToDisplay lhss (fun n _ => ranged_num n))
      have hins := holMlStringWitness_insertEsHOL (primOpToDisplayHOL pop)
        (rhss.map Data.numToDisplay) (holMlStringWitness_primOpToDisplayHOL pop)
        (ranged_mem_map Data.numToDisplay rhss (fun n _ => ranged_num n))
      exact ranged_tuple3 hnums (ranged_string (by decide : NameRanged ":=")) hins
  | case7 w exp =>
      exact ranged_item₂ (by decide : NameRanged "set_global") (ranged_word w)
        (holMlStringWitness_loopExpToDisplay exp)
  | case8 prog1 prog2 ih =>
      refine ranged_list ?_
      intro child hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [DisplayExprRanged]
        decide
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
      exact ih entry
  | case9 nm n1 n2 n3 n4 ms =>
      refine ranged_item (by decide : NameRanged "ffi") ?_
      intro child hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ranged_string (Source.nameRanged_byteString nm)
      simp only [List.mem_append, List.mem_map] at hc
      rcases hc with hc | hc
      · obtain ⟨n, _, rfl⟩ := hc
        exact ranged_num n
      rw [List.mem_singleton] at hc
      rw [hc]
      exact Data.holMlStringWitness_numSetToDisplay ms
  | case10 n =>
      exact Data.holMlStringWitness_itemWithNum "raise" n (by decide)
  | case11 ns =>
      exact Data.holMlStringWitness_itemWithNums "return" ns (by decide)
  | case12 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case13 n =>
      exact Data.holMlStringWitness_itemWithNum "break" n (by decide)
  | case14 n =>
      exact Data.holMlStringWitness_itemWithNum "continue" n (by decide)
  | case15 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case16 n1 n2 =>
      exact Data.holMlStringWitness_itemWithNums "load_32" [n1, n2] (by decide)
  | case17 n1 n2 =>
      exact Data.holMlStringWitness_itemWithNums "load_byte" [n1, n2] (by decide)
  | case18 n1 n2 =>
      exact Data.holMlStringWitness_itemWithNums "store_32" [n1, n2] (by decide)
  | case19 n1 n2 =>
      exact Data.holMlStringWitness_itemWithNums "store_byte" [n1, n2] (by decide)
  | case20 n1 n2 =>
      exact ranged_item₂ (by decide : NameRanged "loc_value")
        (ranged_string (Clos.holMlStringWitness_attachName names (some n1)))
        (ranged_num n2)
  | case21 mop n e =>
      exact ranged_tuple4 (ranged_string (by decide : NameRanged "share_mem"))
        (Asm.holMlStringWitness_asmMemOpToDisplay mop) (ranged_num n)
        (holMlStringWitness_loopExpToDisplay e)
  | case22 cmp n reg p1 p2 ms ih1 ih2 =>
      have hreg := ranged_loopRegImm reg
      refine ranged_item (by decide : NameRanged "if") ?_
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ranged_tuple3 (Asm.holMlStringWitness_asmCmpToDisplay cmp)
          (ranged_num n) hreg
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ih1
      rcases List.mem_cons.mp hc with rfl | hc
      · exact ih2
      rw [List.mem_singleton] at hc
      rw [hc]
      exact Data.holMlStringWitness_numSetToDisplay ms
  | case23 ms1 p ms2 ih =>
      exact ranged_item₃ (by decide : NameRanged "loop")
        (Data.holMlStringWitness_numSetToDisplay ms1) ih
        (Data.holMlStringWitness_numSetToDisplay ms2)
  | case24 p ih =>
      exact ranged_item₁ (by decide : NameRanged "mark") ih
  | case25 exp n =>
      exact ranged_tuple4 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_loopExpToDisplay exp)
        (ranged_string (by decide : NameRanged ":=")) (ranged_num n)
  | case26 target arguments handler =>
      have htarget := ranged_loopTarget names target
      have hargs := ranged_tuple (ranged_mem_map Data.numToDisplay arguments
        (fun n _ => ranged_num n))
      exact ranged_item₂ (by decide : NameRanged "tail_call") htarget hargs
  | case27 target arguments destinations live =>
      have htarget := ranged_loopTarget names target
      have hargs := ranged_tuple (ranged_mem_map Data.numToDisplay arguments
        (fun n _ => ranged_num n))
      have hnone : DisplayExprRanged (Data.emptyItem "no_handler") := by
        simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
        decide
      have hcall : DisplayExprRanged (.item none "call"
          [loopTargetDisplay names target,
            .tuple (arguments.map Data.numToDisplay), Data.numSetToDisplay live,
            Data.emptyItem "no_handler"]) :=
        ranged_item₄ (by decide : NameRanged "call") htarget hargs
          (Data.holMlStringWitness_numSetToDisplay live) hnone
      have hnums : DisplayExprRanged (.tuple (destinations.map Data.numToDisplay)) :=
        ranged_tuple (ranged_mem_map Data.numToDisplay destinations (fun n _ => ranged_num n))
      exact ranged_tuple3 hnums (ranged_string (by decide : NameRanged ":=")) hcall
  | case28 target arguments destinations live n1 p1 p2 ms ih1 ih2 =>
      have htarget := ranged_loopTarget names target
      have hargs := ranged_tuple (ranged_mem_map Data.numToDisplay arguments
        (fun n _ => ranged_num n))
      have hhandler : DisplayExprRanged (.item none "handler"
          [.tuple [Data.numToDisplay n1, loopProgToDisplay names p1,
            loopProgToDisplay names p2, Data.numSetToDisplay ms]]) :=
        ranged_item₁ (by decide : NameRanged "handler")
          (ranged_tuple4 (ranged_num n1) ih1 ih2
            (Data.holMlStringWitness_numSetToDisplay ms))
      have hcall : DisplayExprRanged (.item none "call"
          [loopTargetDisplay names target,
            .tuple (arguments.map Data.numToDisplay), Data.numSetToDisplay live,
            .item none "handler"
              [.tuple [Data.numToDisplay n1, loopProgToDisplay names p1,
                loopProgToDisplay names p2, Data.numSetToDisplay ms]]]) :=
        ranged_item₄ (by decide : NameRanged "call") htarget hargs
          (Data.holMlStringWitness_numSetToDisplay live) hhandler
      have hnums : DisplayExprRanged (.tuple (destinations.map Data.numToDisplay)) :=
        ranged_tuple (ranged_mem_map Data.numToDisplay destinations (fun n _ => ranged_num n))
      exact ranged_tuple3 hnums (ranged_string (by decide : NameRanged ":=")) hcall

theorem holMlStringWitness_panProgToDisplay {width : Nat} [NeZero width]
    (program : ProgHOL width) :
    DisplayExprRanged (panProgToDisplay program) := by
  fun_induction panProgToDisplay program with
  | case1 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case2 s vk v e =>
      exact ranged_item₄ (by decide : NameRanged "shared_mem_load")
        (holMlStringWitness_opSizeToDisplayHOL s)
        (ranged_string (Source.nameRanged_byteString (varKindToStrHOL vk)))
        (ranged_string (Source.nameRanged_byteString v))
        (holMlStringWitness_panExpToDisplay e)
  | case3 s e1 e2 =>
      exact ranged_item₃ (by decide : NameRanged "shared_mem_store")
        (holMlStringWitness_opSizeToDisplayHOL s)
        (holMlStringWitness_panExpToDisplay e1)
        (holMlStringWitness_panExpToDisplay e2)
  | case4 f e1 e2 e3 e4 =>
      exact ranged_item₅ (by decide : NameRanged "ext_call")
        (ranged_string (Source.nameRanged_byteString f))
        (holMlStringWitness_panExpToDisplay e1)
        (holMlStringWitness_panExpToDisplay e2)
        (holMlStringWitness_panExpToDisplay e3)
        (holMlStringWitness_panExpToDisplay e4)
  | case5 e p1 p2 ih1 ih2 =>
      exact ranged_item₃ (by decide : NameRanged "if")
        (holMlStringWitness_panExpToDisplay e) ih1 ih2
  | case6 e p ih =>
      exact ranged_item₂ (by decide : NameRanged "while")
        (holMlStringWitness_panExpToDisplay e) ih
  | case7 n shape e p ih =>
      have htuple : DisplayExprRanged (.tuple [.string "local",
          .string (Source.byteString (shapeToStrHOL shape)),
          .string (Source.byteString n), .string ":=",
          panExpToDisplay e]) :=
        ranged_tuple5 (ranged_string (by decide : NameRanged "local"))
          (ranged_string (Source.nameRanged_byteString (shapeToStrHOL shape)))
          (ranged_string (Source.nameRanged_byteString n))
          (ranged_string (by decide : NameRanged ":="))
          (holMlStringWitness_panExpToDisplay e)
      exact ranged_item₂ (by decide : NameRanged "dec") htuple ih
  | case8 vk n exp =>
      exact ranged_tuple4
        (ranged_string (Source.nameRanged_byteString (varKindToStrHOL vk)))
        (ranged_string (Source.nameRanged_byteString n))
        (ranged_string (by decide : NameRanged ":="))
        (holMlStringWitness_panExpToDisplay exp)
  | case9 v pop es =>
      have hins := holMlStringWitness_insertEsHOL (primOpToDisplayHOL pop)
        (es.map panExpToDisplay) (holMlStringWitness_primOpToDisplayHOL pop)
        (ranged_mem_map panExpToDisplay es
          (fun e _ => holMlStringWitness_panExpToDisplay e))
      exact ranged_tuple3 (ranged_string (Source.nameRanged_byteString v))
        (ranged_string (by decide : NameRanged ":=")) hins
  | case10 e1 e2 =>
      exact ranged_tuple4 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_panExpToDisplay e1)
        (ranged_string (by decide : NameRanged ":="))
        (holMlStringWitness_panExpToDisplay e2)
  | case11 e1 e2 =>
      exact ranged_tuple5 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_panExpToDisplay e1)
        (ranged_string (by decide : NameRanged ":="))
        (ranged_string (by decide : NameRanged "32bit"))
        (holMlStringWitness_panExpToDisplay e2)
  | case12 e1 e2 =>
      exact ranged_tuple5 (ranged_string (by decide : NameRanged "mem"))
        (holMlStringWitness_panExpToDisplay e1)
        (ranged_string (by decide : NameRanged ":="))
        (ranged_string (by decide : NameRanged "byte"))
        (holMlStringWitness_panExpToDisplay e2)
  | case13 k str =>
      exact ranged_item₂ (by decide : NameRanged "annot")
        (ranged_string (Source.nameRanged_byteString (escapeStr k)))
        (ranged_string (Source.nameRanged_byteString (escapeStr str)))
  | case14 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case15 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case16 =>
      simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
      decide
  | case17 e =>
      exact ranged_item₁ (by decide : NameRanged "return")
        (holMlStringWitness_panExpToDisplay e)
  | case18 n e =>
      exact ranged_item₂ (by decide : NameRanged "raise")
        (ranged_string (Source.nameRanged_byteString n))
        (holMlStringWitness_panExpToDisplay e)
  | case19 prog1 prog2 ih =>
      refine ranged_list ?_
      intro child hc
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · simp only [DisplayExprRanged]
        decide
      obtain ⟨entry, hentry, rfl⟩ := List.mem_map.mp hc
      exact ih entry
  | case20 f args =>
      have hargs := ranged_tuple (ranged_mem_map panExpToDisplay args
        (fun e _ => holMlStringWitness_panExpToDisplay e))
      exact ranged_item₂ (by decide : NameRanged "tail_call")
        (ranged_string (Source.nameRanged_byteString f)) hargs
  | case21 f args =>
      have hargs := ranged_tuple (ranged_mem_map panExpToDisplay args
        (fun e _ => holMlStringWitness_panExpToDisplay e))
      have hnone : DisplayExprRanged (Data.emptyItem "no_handler") := by
        simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
        decide
      exact ranged_item₃ (by decide : NameRanged "call")
        (ranged_string (Source.nameRanged_byteString f)) hargs hnone
  | case22 f args v1 v2 p ih =>
      have hargs := ranged_tuple (ranged_mem_map panExpToDisplay args
        (fun e _ => holMlStringWitness_panExpToDisplay e))
      have hhandler : DisplayExprRanged (.item none "handler"
          [.tuple [.string (Source.byteString v1), .string (Source.byteString v2),
            panProgToDisplay p]]) :=
        ranged_item₁ (by decide : NameRanged "handler")
          (ranged_tuple3 (ranged_string (Source.nameRanged_byteString v1))
            (ranged_string (Source.nameRanged_byteString v2)) ih)
      exact ranged_item₃ (by decide : NameRanged "call")
        (ranged_string (Source.nameRanged_byteString f)) hargs hhandler
  | case23 f args _vk v =>
      have hargs := ranged_tuple (ranged_mem_map panExpToDisplay args
        (fun e _ => holMlStringWitness_panExpToDisplay e))
      have hnone : DisplayExprRanged (Data.emptyItem "no_handler") := by
        simp only [Data.emptyItem, DisplayExprRanged, NameRanged]
        decide
      have hcall : DisplayExprRanged (.item none "call"
          [.string (Source.byteString f), .tuple (args.map panExpToDisplay),
            Data.emptyItem "no_handler"]) :=
        ranged_item₃ (by decide : NameRanged "call")
          (ranged_string (Source.nameRanged_byteString f)) hargs hnone
      exact ranged_tuple3 (ranged_string (Source.nameRanged_byteString v))
        (ranged_string (by decide : NameRanged ":=")) hcall
  | case24 f args _vk v v1 v2 p ih =>
      have hargs := ranged_tuple (ranged_mem_map panExpToDisplay args
        (fun e _ => holMlStringWitness_panExpToDisplay e))
      have hhandler : DisplayExprRanged (.item none "handler"
          [.tuple [.string (Source.byteString v1), .string (Source.byteString v2),
            panProgToDisplay p]]) :=
        ranged_item₁ (by decide : NameRanged "handler")
          (ranged_tuple3 (ranged_string (Source.nameRanged_byteString v1))
            (ranged_string (Source.nameRanged_byteString v2)) ih)
      have hcall : DisplayExprRanged (.item none "call"
          [.string (Source.byteString f), .tuple (args.map panExpToDisplay),
            .item none "handler"
              [.tuple [.string (Source.byteString v1), .string (Source.byteString v2),
                panProgToDisplay p]]]) :=
        ranged_item₃ (by decide : NameRanged "call")
          (ranged_string (Source.nameRanged_byteString f)) hargs hhandler
      exact ranged_tuple3 (ranged_string (Source.nameRanged_byteString v))
        (ranged_string (by decide : NameRanged ":=")) hcall
  | case25 v shape f args p ih =>
      have hcall : DisplayExprRanged (.item none "call"
          [.string (Source.byteString f), .tuple (args.map panExpToDisplay)]) :=
        ranged_item₂ (by decide : NameRanged "call")
          (ranged_string (Source.nameRanged_byteString f))
          (ranged_tuple (ranged_mem_map panExpToDisplay args
            (fun e _ => holMlStringWitness_panExpToDisplay e)))
      have htuple : DisplayExprRanged (.tuple [.string (Source.byteString (shapeToStrHOL shape)),
          .string (Source.byteString v), .string ":=",
          .item none "call" [.string (Source.byteString f),
            .tuple (args.map panExpToDisplay)]]) :=
        ranged_tuple4
          (ranged_string (Source.nameRanged_byteString (shapeToStrHOL shape)))
          (ranged_string (Source.nameRanged_byteString v))
          (ranged_string (by decide : NameRanged ":=")) hcall
      exact ranged_item₂ (by decide : NameRanged "dec") htuple ih

theorem holMlStringWitness_panFunToDisplay {width : Nat} [NeZero width]
    (declaration : DeclHOL width) :
    DisplayExprRanged (panFunToDisplay declaration) := by
  cases declaration with
  | function declaration =>
      have hparams : DisplayExprRanged (.tuple (declaration.params.map fun entry =>
          .tuple [.string (Source.byteString entry.1), .string ":",
            .string (Source.byteString (shapeToStrHOL entry.2))])) :=
        ranged_tuple (ranged_mem_map
          (fun entry : MlS × ShapeHOL =>
            .tuple [.string (Source.byteString entry.1), .string ":",
              .string (Source.byteString (shapeToStrHOL entry.2))])
          declaration.params (fun entry _ => by
            exact ranged_tuple3
              (ranged_string (Source.nameRanged_byteString entry.1))
              (ranged_string (by decide : NameRanged ":"))
              (ranged_string (Source.nameRanged_byteString (shapeToStrHOL entry.2)))))
      exact ranged_tuple5 (ranged_string (by decide : NameRanged "func"))
        (ranged_string (Source.nameRanged_byteString (shapeToStrHOL declaration.returnShape)))
        (ranged_string (Source.nameRanged_byteString declaration.name))
        hparams (holMlStringWitness_panProgToDisplay declaration.body)
  | decl shape name expression =>
      exact ranged_tuple5 (ranged_string (by decide : NameRanged "global"))
        (ranged_string (Source.nameRanged_byteString (shapeToStrHOL shape)))
        (ranged_string (Source.nameRanged_byteString name))
        (ranged_string (by decide : NameRanged ":="))
        (holMlStringWitness_panExpToDisplay expression)
  | name name fields =>
      have hfields : DisplayExprRanged (.tuple (fields.map fun entry =>
          .tuple [.string (Source.byteString entry.1), .string ":",
            .string (Source.byteString (shapeToStrHOL entry.2))])) :=
        ranged_tuple (ranged_mem_map
          (fun entry : MlS × ShapeHOL =>
            .tuple [.string (Source.byteString entry.1), .string ":",
              .string (Source.byteString (shapeToStrHOL entry.2))])
          fields (fun entry _ => ranged_tuple3
            (ranged_string (Source.nameRanged_byteString entry.1))
            (ranged_string (by decide : NameRanged ":"))
            (ranged_string (Source.nameRanged_byteString (shapeToStrHOL entry.2)))))
      exact ranged_tuple3 (ranged_string (by decide : NameRanged "struct"))
        (ranged_string (Source.nameRanged_byteString name)) hfields
  | exnDecl exception shape =>
      exact ranged_tuple4 (ranged_string (by decide : NameRanged "exception"))
        (ranged_string (Source.nameRanged_byteString exception))
        (ranged_string (by decide : NameRanged ":"))
        (ranged_string (Source.nameRanged_byteString (shapeToStrHOL shape)))

theorem holMlStringWitness_crepFunToDisplay {width : Nat} [NeZero width]
    (entry : MlS × List Nat × CrepProgHOL width) :
    DisplayExprRanged (crepFunToDisplay entry) := by
  obtain ⟨nm, args, body⟩ := entry
  exact ranged_tuple4 (ranged_string (by decide : NameRanged "func"))
    (ranged_string (Source.nameRanged_byteString nm))
    (ranged_tuple (ranged_mem_map Data.numToDisplay args (fun n _ => ranged_num n)))
    (holMlStringWitness_crepProgToDisplay body)

theorem holMlStringWitness_loopFunToDisplay {width : Nat} [NeZero width]
    (names : Spt MlString) (entry : Nat × List Nat × HolLoopProg width) :
    DisplayExprRanged (loopFunToDisplay names entry) := by
  obtain ⟨n, args, body⟩ := entry
  exact ranged_tuple4 (ranged_string (by decide : NameRanged "func"))
    (ranged_string (Clos.holMlStringWitness_attachName names (some n)))
    (ranged_tuple (ranged_mem_map Data.numToDisplay args (fun n _ => ranged_num n)))
    (holMlStringWitness_loopProgToDisplay names body)

theorem holStrTreeWitness_panToStrs {width : Nat} [NeZero width]
    (declarations : List (DeclHOL width)) :
    ∀ d ∈ declarations, DisplayStrTreeRanged (displayToStrTree (panFunToDisplay d)) := by
  intro d _
  exact displayToStrTree_ranged (holMlStringWitness_panFunToDisplay d)

theorem holStrTreeWitness_crepToStrs {width : Nat} [NeZero width]
    (functions : List (MlS × List Nat × CrepProgHOL width)) :
    ∀ f ∈ functions, DisplayStrTreeRanged (displayToStrTree (crepFunToDisplay f)) := by
  intro f _
  exact displayToStrTree_ranged (holMlStringWitness_crepFunToDisplay f)

theorem holStrTreeWitness_loopToStrs {width : Nat} [NeZero width] (names : Spt MlString)
    (functions : List (Nat × List Nat × HolLoopProg width)) :
    ∀ f ∈ functions,
      DisplayStrTreeRanged (displayToStrTree (loopFunToDisplay names f)) := by
  intro f _
  exact displayToStrTree_ranged (holMlStringWitness_loopFunToDisplay names f)
