module

public import Flapjack.Pancake.PanPasses
public import Flapjack.Pancake.PanPasses.Display
public import Flapjack.Pancake.PanToTarget
public import Flapjack.Pancake.Proofs.PanToTarget.CompileProgEq
public import Flapjack.Pancake.PanSimp
public import Flapjack.Pancake.PanStructs.CompileDeclsExact
public import Flapjack.Pancake.PanGlobals.CompileTopExact
public import Flapjack.Pancake.PanToCrep.CompileExact
public import Flapjack.Pancake.CrepInline.Canonical
public import Flapjack.Pancake.CrepArith
public import Flapjack.Pancake.CrepToLoop.ContextExact
public import Flapjack.Pancake.LoopLive
public import Flapjack.Pancake.LoopToWord.CompFuncExact
public import Flapjack.Pancake.WordLang.MaxVar
public import Flapjack.Compiler.Backend.Backend
public import Flapjack.Compiler.Backend.WordToWord.Compile
public import Flapjack.Compiler.Backend.WordSimp
public import Flapjack.Compiler.Backend.WordInst
public import Flapjack.Compiler.Backend.WordAlloc.FullSSA
public import Flapjack.Compiler.Backend.WordAlloc.RemoveDead
public import Flapjack.Compiler.Backend.WordCse.Transform
public import Flapjack.Compiler.Backend.WordCopy
public import Flapjack.Compiler.Backend.WordUnreach
public import Flapjack.Compiler.Backend.WordRemove
public import Flapjack.Compiler.Backend.WordToStack.NativeTopCompile
public import Flapjack.Compiler.Backend.WordToStack.StubNames
public import Flapjack.Compiler.Backend.StackRawCall
public import Flapjack.Compiler.Backend.StackAlloc.Compile
public import Flapjack.Compiler.Backend.StackAlloc.StubNames
public import Flapjack.Compiler.Backend.StackRemove.Compile
public import Flapjack.Compiler.Backend.StackRemove.StubNames
public import Flapjack.Compiler.Backend.StackNames.ProgramNames
public import Flapjack.Compiler.Backend.StackToLab.Native
public import Flapjack.Compiler.Backend.LabFilter
public import Flapjack.Compiler.Backend.LabToTarget.Compile
public import Flapjack.Compiler.Backend.DataToWord.MaxHeapLimit
public import Flapjack.Compiler.Backend.PresLang.Source
public import Flapjack.Compiler.Backend.PresLang.Flat
public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.PresLang.Bvl
public import Flapjack.Compiler.Backend.PresLang.Bvi
public import Flapjack.Compiler.Backend.PresLang.Data
public import Flapjack.Compiler.Backend.PresLang.Word
public import Flapjack.Compiler.Backend.PresLang.Stack
public import Flapjack.Compiler.Backend.PresLang.Lab

@[expose] public section

/-!
Exact ports of `cakeml/compiler/backend/backend_passesScript.sml`'s
`any_prog`/`any_prog_pp`/`pp_with_title` and
`cakeml/pancake/pan_passesScript.sml`'s `any_pan_prog`, `pan_to_target_all`,
`compile_prog_eq_pan_to_target_all`, `pan_compile_tap` and `compile_alt`.
-/

namespace Flapjack.Pancake.PanPasses

open Flapjack Flapjack.Pancake.PanLang Flapjack.Compiler.Backend
open Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Encoders.Asm

/-- HOL `backend_passesScript.sml:12-22` `any_prog`. Each constructor payload
is a reviewed exact carrier and the names map is the canonical `Spt MlString`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "any_prog"
  (words_as_type_indexed_bitvec)]
inductive AnyProgHOL (width : Nat) [NeZero width] where
  | source (decs : List AstHOL.Dec)
  | flat (exps : List FlatLang.Exp)
  | clos (decs : List ClosLang.Exp) (funs : List (Nat × Nat × ClosLang.Exp))
  | bvl (funs : List (Nat × Nat × Bvl.Exp)) (names : Spt MlString)
  | bvi (funs : List (Nat × Nat × Bvi.Exp)) (names : Spt MlString)
  | data (funs : List (Nat × Nat × DataLang.Prog)) (names : Spt MlString)
  | word (funs : List (Nat × Nat × WordLangProgHOL (BitVec width)))
      (names : Spt MlString)
  | stack (funs : List (Nat × StackLang.HolProg width)) (names : Spt MlString)
  | lab (secs : List (LabSem.LabSectionHOL width)) (names : Spt MlString)

/-- HOL `pan_passesScript.sml:12-17` `any_pan_prog`. The constructors use the
reviewed exact `DeclHOL`, `CrepProgHOL`, `HolLoopProg`, `Spt MlString` and
`AnyProgHOL`. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "any_pan_prog"
  (words_as_type_indexed_bitvec)]
inductive AnyPanProgHOL (width : Nat) [NeZero width] where
  | pan (program : List (DeclHOL width))
  | crep (program : List (MlString × List Nat × CrepProgHOL width))
  | loop (program : List (Nat × List Nat × HolLoopProg width)) (names : Spt MlString)
  | cake (program : AnyProgHOL width)

/-- Flapjack rendering of HOL `backend_passesScript.sml:493-504` `any_prog_pp`.
Untagged because HOL returns the `mlstring app_list` display tree while the
lean stage printers return flattened `List String` fragments. -/
def anyProgPPHOL {width : Nat} [NeZero width] : AnyProgHOL width → List String
  | .source decs => Compiler.Backend.PresLang.Source.sourceToStrs decs
  | .flat exps => Compiler.Backend.PresLang.Flat.flatToStrs exps
  | .clos decs funs => Compiler.Backend.PresLang.Clos.closToStrs decs funs
  | .bvl funs names => Compiler.Backend.PresLang.Bvl.bvlToStrs names funs
  | .bvi funs names => Compiler.Backend.PresLang.Bvi.bviToStrs names funs
  | .data funs names => Compiler.Backend.PresLang.Data.dataToStrs names funs
  | .word funs names => Compiler.Backend.PresLang.Word.wordToStrs names funs
  | .stack funs names =>
      Compiler.Backend.PresLang.Stack.stackToStrs names
        (funs.map fun entry => (entry.1, Compiler.Backend.PresLang.Stack.fromHol entry.2))
  | .lab secs names => Compiler.Backend.PresLang.Lab.labToStrs names secs

/-- Flapjack rendering of HOL `backend_passesScript.sml:506-510` `pp_with_title`
in the flattened fragment-list form. Untagged because HOL returns the
`mlstring app_list` tree while this helper concatenates `List String`. -/
def ppWithTitleHOL {α : Type} (pp : α → List String) (entry : MlString × α)
    (acc : List String) : List String :=
  ["# ", Compiler.Backend.PresLang.Source.byteString entry.1, "\n\n"] ++
    pp entry.2 ++ acc

/-- Flapjack rendering of HOL `pan_passesScript.sml:660-666` `any_pan_prog_pp`.
Untagged because HOL returns the `mlstring app_list` display tree while the
stage printers return flattened `List String` fragments. -/
def anyPanProgPPHOL {width : Nat} [NeZero width] : AnyPanProgHOL width → List String
  | .pan program => panToStrs program
  | .crep program => crepToStrs program
  | .loop program names => loopToStrs names program
  | .cake program => anyProgPPHOL program

/-- HOL `backend_passesScript.sml:349-355` `from_lab_all`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_lab_all_def"
  (words_as_type_indexed_bitvec)]
def fromLabAllHOL {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString) (program : LabSem.LabProgHOL width)
    (bm : List (BitVec width)) :
    List (MlString × AnyProgHOL width) ×
      Option (List (BitVec 8) × List (BitVec width) × Backend.Config) :=
  let program := LabFilter.filterSkip program
  let ps := ps ++ [(ofString "after filter_skip", .lab program names)]
  let program := LabToTarget.compileLab asmConf config.labConf program
  (ps, Backend.attachBitmaps names config bm program)

/-- HOL `backend_passesScript.sml:363-382` `from_stack_all`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_stack_all_def"
  (words_as_type_indexed_bitvec)]
def fromStackAllHOL {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString)
    (program : List (Nat × StackLang.HolProg width)) (bm : List (BitVec width)) :
    List (MlString × AnyProgHOL width) ×
      Option (List (BitVec 8) × List (BitVec width) × Backend.Config) :=
  let maxHeap := 2 * DataToWord.maxHeapLimit width config.dataConf - 1
  let sp := asmConf.regCount - (asmConf.avoidRegs.length + 3)
  let prog := StackRawCall.compile program
  let ps := ps ++ [(ofString "after stack_rawcall", .stack prog names)]
  let prog := StackAlloc.compile config.dataConf prog
  let ps := ps ++ [(ofString "after stack_alloc", .stack prog names)]
  let prog := StackRemove.compileHOL config.stackConf.jump asmConf.addrOffset
    (StackToLab.isGenGc config.dataConf.gcKind) maxHeap sp
    BvlToBvi.initGlobalsLocation prog
  let ps := ps ++ [(ofString "after stack_remove", .stack prog names)]
  let prog := StackNames.compileHOL config.stackConf.regNames prog
  let ps := ps ++ [(ofString "after stack_names", .stack prog names)]
  let prog := prog.map StackToLab.progToSectionHOL
  let ps := ps ++ [(ofString "after stack_to_lab", .lab prog names)]
  fromLabAllHOL ps asmConf config names prog bm

/-- HOL `backend_passesScript.sml:391-397` `from_word_all`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_word_all_def"
  (words_as_type_indexed_bitvec)]
def fromWordAllHOL {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    List (MlString × AnyProgHOL width) ×
      Option (List (BitVec 8) × List (BitVec width) × Backend.Config) :=
  let (bm, wordConf, _frames, program) :=
    WordToStack.Native.compileNative asmConf config.stackConf.perfCalls program
  let ps := ps ++ [(ofString "after word_to_stack", .stack program names)]
  let config := { config with wordConf := wordConf }
  fromStackAllHOL ps asmConf config names program bm

/-- HOL `backend_passesScript.sml:193-225` `word_internal_all`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "word_internal_all_def"
  (words_as_type_indexed_bitvec)]
def wordInternalAllHOL {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (ps : List (MlString × AnyProgHOL width))
    (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    List (Nat × Nat × WordLangProgHOL (BitVec width)) ×
      List (MlString × AnyProgHOL width) :=
  let twoReg := asmConf.twoRegArith
  let p := program.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordSimp.compileExp prog)
  let ps := ps ++ [(ofString "after word_simp", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordInst.instSelect asmConf (maxVarHOL prog + 1) prog)
  let ps := ps ++ [(ofString "after word_inst", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordAlloc.fullSsaCcTrans argCount prog)
  let ps := ps ++ [(ofString "after word_ssa", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordAlloc.removeDeadProg prog)
  let ps := ps ++ [(ofString "after remove_dead in word_ssa", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordCse.wordCommonSubexpElim prog)
  let ps := ps ++ [(ofString "after word_cse", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordCopy.copyProp prog)
  let ps := ps ++ [(ofString "after word_copy", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordInst.threeToTwoRegProg twoReg prog)
  let ps := ps ++ [(ofString "after three_to_two_reg from word_inst", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordUnreach.removeUnreach prog)
  let ps := ps ++ [(ofString "after word_unreach", .word p names)]
  let p := p.map fun (nameNum, argCount, prog) =>
    (nameNum, argCount, WordAlloc.removeDeadProg prog)
  let ps := ps ++ [(ofString "after remove_dead in word_alloc", .word p names)]
  (p, ps)

/-- HOL `backend_passesScript.sml:406-420` `from_word_0_all`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_word_0_all_def"
  (words_as_type_indexed_bitvec)]
def fromWord0AllHOL {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    List (MlString × AnyProgHOL width) ×
      Option (List (BitVec 8) × List (BitVec width) × Backend.Config) :=
  let wordConf := config.wordToWordConf
  let (p, ps) := wordInternalAllHOL asmConf ps names program
  let regCount := asmConf.regCount - (5 + asmConf.avoidRegs.length)
  let alg := wordConf.regAlg
  let (nOracles, col) := WordToWord.nextNOracle p.length wordConf.colOracle
  let p := (p.zip nOracles).map fun entry =>
    let (nameNum, argCount, prog) := entry.1
    (nameNum, argCount,
      WordRemove.removeMustTerminate
        (Flapjack.WordAlloc.wordAlloc nameNum asmConf alg regCount prog entry.2))
  let ps := ps ++ [(ofString "after word_alloc (and remove_must_terminate)",
    .word p names)]
  let config := { config with
    wordToWordConf := { config.wordToWordConf with colOracle := col } }
  fromWordAllHOL ps asmConf config names p

/-- HOL `pan_passesScript.sml:20-63` `pan_to_target_all`. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "pan_to_target_all_def"
  (words_as_type_indexed_bitvec)]
noncomputable def panToTargetAllHOL {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (program : List (DeclHOL width)) :
    List (MlString × AnyPanProgHOL width) ×
      Option (List (BitVec 8) × List (BitVec width) × Backend.Config) :=
  let prog1 := PanToTarget.mainFirstHOL program
  let ps := [(ofString "initial pancake program", .pan prog1)]
  let prog_a0 := panSimpDeclsHOL prog1
  let ps := ps ++ [(ofString "after pan_simp", .pan prog_a0)]
  let prog_a1 := Pancake.PanStructs.CompileShapeExact.compileTopExact prog_a0
  let ps := ps ++ [(ofString "after pan_structs", .pan prog_a1)]
  let prog_a := compileTopExactHOL prog_a1 (ofString "main")
  let ps := ps ++ [(ofString "after pan_globals", .pan prog_a)]
  let prog_b0 := compileToCrepExactHOLW prog_a
  let ps := ps ++ [(ofString "after pan_to_crep", .crep prog_b0)]
  let inl_fs_names := ((functionsHOL (prog_a.filter inlinableHOL)).map Prod.fst)
  let prog_bi := CrepInlineCanonical.compileInlTopHOLExact inl_fs_names prog_b0
  let ps := ps ++ [(ofString "after crep_inline", .crep prog_bi)]
  let prog_b := prog_bi.map fun entry =>
    (entry.1, entry.2.1, crepSimpProgHOL entry.2.2)
  let ps := ps ++ [(ofString "after crep_arith", .crep prog_b)]
  let fnums := (List.range prog_b.length).map fun n => n + firstLoopName
  let funcs := crepToLoopMakeFuncsExactHOL prog_b
  let target := asmConf.isa
  let comp := compFuncHOLExact target funcs
  let prog_b1 := List.zipWith (fun n entry =>
    (n, List.range entry.2.1.length, comp entry.2.1 entry.2.2)) fnums prog_b
  let prog_c := prog_b1.map fun entry =>
    (entry.1, entry.2.1, optimiseHOL entry.2.2)
  let prog2 := loopToWordCompileProgHOL prog_c
  let names := sptFromAList
    ((Flapjack.Basis.Pure.MlList.sort (fun a b : Nat => decide (a < b))
      (prog2.map Prod.fst)).zip
      (ofString "generated_main" :: (functionsHOL prog1).map Prod.fst))
  let names := sptUnion (sptFromAList
    (WordToStack.stubNames () ++ StackAlloc.stubNames () ++ StackRemove.stubNames ()))
    names
  let ps := ps ++ [(ofString "after crep_to_loop", .loop prog_b1 names)]
  let ps := ps ++ [(ofString "after loop_optimise", .loop prog_c names)]
  let ps := ps ++ [(ofString "after loop_to_word", .cake (.word prog2 names))]
  let config := { config with exported := PanToTarget.exportsHOL program }
  let (ps1, out) := fromWord0AllHOL [] asmConf config names prog2
  (ps ++ ps1.map (fun entry => (entry.1, .cake entry.2)), out)

/-- HOL `backend_passesScript.sml:357-359` `from_lab_thm`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_lab_thm"
  (words_as_type_indexed_bitvec)]
theorem fromLabAllHOL_thm {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString) (program : LabSem.LabProgHOL width)
    (bm : List (BitVec width)) :
    (fromLabAllHOL ps asmConf config names program bm).2 =
      Backend.fromLab asmConf config names program bm := by
  unfold fromLabAllHOL Backend.fromLab Backend.attachBitmaps LabToTarget.compile
  rfl

/-- HOL `backend_passesScript.sml:384-386` `from_stack_thm`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_stack_thm"
  (words_as_type_indexed_bitvec)]
theorem fromStackAllHOL_thm {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString)
    (program : List (Nat × StackLang.HolProg width)) (bm : List (BitVec width)) :
    (fromStackAllHOL ps asmConf config names program bm).2 =
      Backend.fromStack asmConf config names program bm := by
  unfold fromStackAllHOL Backend.fromStack StackToLab.compile
  rw [fromLabAllHOL_thm]

/-- HOL `backend_passesScript.sml:399-401` `from_word_thm`. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_word_thm"
  (words_as_type_indexed_bitvec)]
theorem fromWordAllHOL_thm {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    (fromWordAllHOL ps asmConf config names program).2 =
      Backend.fromWord asmConf config names program := by
  unfold fromWordAllHOL Backend.fromWord
  rw [fromStackAllHOL_thm]

/-- HOL `backend_passesScript.sml:422-424` `from_word_0_thm`: the statement
holds for every trace prefix `ps`, not only the empty list. -/
@[hol "cakeml/compiler/backend/backend_passesScript.sml" "from_word_0_thm"
  (words_as_type_indexed_bitvec)]
theorem fromWord0AllHOL_thm {width : Nat} [NeZero width]
    (ps : List (MlString × AnyProgHOL width)) (asmConf : AsmConfigExact width)
    (config : Backend.Config) (names : Spt MlString)
    (program : List (Nat × Nat × WordLangProgHOL (BitVec width))) :
    (fromWord0AllHOL ps asmConf config names program).2 =
      Backend.fromWord0 asmConf config names program := by
  unfold fromWord0AllHOL wordInternalAllHOL Backend.fromWord0
    WordToWord.compile WordToWord.fullCompileSingle WordToWord.compileSingle
  rw [fromWordAllHOL_thm]
  simp only [List.map_map, Function.comp_def]
  rw [List.zip_map_left]
  simp only [List.map_map, Function.comp_def, List.length_map]
  rfl

private theorem compileProgHOLExact_eq_staged {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (prog_a : List (DeclHOL width)) :
    let prog_b0 := compileToCrepExactHOLW prog_a
    let inl_fs_names := ((functionsHOL (prog_a.filter inlinableHOL)).map Prod.fst)
    let prog_bi := CrepInlineCanonical.compileInlTopHOLExact inl_fs_names prog_b0
    let prog_b := prog_bi.map fun entry =>
      (entry.1, entry.2.1, crepSimpProgHOL entry.2.2)
    let fnums := (List.range prog_b.length).map fun n => n + firstLoopName
    let funcs := crepToLoopMakeFuncsExactHOL prog_b
    let comp := compFuncHOLExact asmConf.isa funcs
    let prog_b1 := List.zipWith (fun n entry =>
      (n, List.range entry.2.1.length, comp entry.2.1 entry.2.2)) fnums prog_b
    let prog_c := prog_b1.map fun entry =>
      (entry.1, entry.2.1, optimiseHOL entry.2.2)
    compileProgHOLExact asmConf.isa (compileProgDeclsHOLW prog_a) = prog_c := by
  dsimp only [compileProgHOLExact, compileProgDeclsHOLW]
  have hfuncs :
      crepToLoopMakeFuncsExactHOL
        (List.map (fun entry => (entry.1, entry.2.1, crepSimpProgHOL entry.2.2))
          (CrepInlineCanonical.compileInlTopHOLExact
            (List.map Prod.fst (functionsHOL (List.filter inlinableHOL prog_a)))
            (compileToCrepExactHOLW prog_a))) =
      crepToLoopMakeFuncsExactHOL
        (CrepInlineCanonical.compileInlTopHOLExact
          (List.map Prod.fst (functionsHOL (List.filter inlinableHOL prog_a)))
          (compileToCrepExactHOLW prog_a)) :=
    Flapjack.panPassesMakeFuncsMapHOL _ crepSimpProgHOL
  rw [hfuncs]
  simp only [List.length_map, List.zipWith_map_right, List.map_zipWith]

/-- HOL `pan_passesScript.sml:99-101` `compile_prog_eq_pan_to_target_all`.
    Proof-length note: HOL's proof is 6 lines; this port is about 4.3x that with
    the staged compilation helpers counted, because the definition unfoldings
    and stage equality are written out explicitly. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "compile_prog_eq_pan_to_target_all"
  (words_as_type_indexed_bitvec)]
theorem compileProgEqPanToTargetAll {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (program : List (DeclHOL width)) :
    PanToTarget.compileProgHOL asmConf config program =
      (panToTargetAllHOL asmConf config program).2 := by
  rw [PanToTarget.compileProgEqHOL]
  unfold panToTargetAllHOL
  simp only [fromWord0AllHOL_thm]
  unfold panToWordCompileProgHOL
  dsimp only
  have hstage := compileProgHOLExact_eq_staged asmConf
    (compileTopExactHOL
      (Pancake.PanStructs.CompileShapeExact.compileTopExact
        (panSimpDeclsHOL (PanToTarget.mainFirstHOL program)))
      (ofString "main"))
  rw [hstage]
  rfl

/-- Flapjack rendering of HOL `pan_passesScript.sml:668-675` `pan_compile_tap`.
Untagged because its second component is the flattened `List String` rendering
while HOL returns an `mlstring app_list`; its first projection matches HOL's
`pan_compile_tap` and is what `compileAlt` states. -/
noncomputable def panCompileTapHOL {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Backend.Config)
    (program : List (DeclHOL width)) :
    Option (List (BitVec 8) × List (BitVec width) × Backend.Config) × List String :=
  if config.tapConf.exploreFlag then
    let (ps, out) := panToTargetAllHOL asmConf config program
    (out, ps.foldr (fun entry acc => ppWithTitleHOL anyPanProgPPHOL entry acc) [])
  else
    (PanToTarget.compileProgHOL asmConf config program, [])

/-- HOL `pan_passesScript.sml:676-680` `compile_alt`. -/
@[hol "cakeml/pancake/pan_passesScript.sml" "compile_alt"
  (words_as_type_indexed_bitvec)]
theorem compileAlt {width : Nat} [NeZero width]
    (asmConf : AsmConfigExact width) (config : Flapjack.Compiler.Backend.Backend.Config)
    (program : List (DeclHOL width)) :
    PanToTarget.compileProgHOL asmConf config program =
      (panCompileTapHOL asmConf config program).1 := by
  unfold panCompileTapHOL
  cases h : config.tapConf.exploreFlag with
  | false => simp
  | true =>
      simp
      exact compileProgEqPanToTargetAll asmConf config program

end Flapjack.Pancake.PanPasses