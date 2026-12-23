module

public import Flapjack.Compiler.Backend.PresLang.Asm
public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.StackLang.Prog
public import Flapjack.Misc.AppList
public import Flapjack.Compiler.Backend.PresLang.Hex

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! StackLang explorer display following the `stack_*_to_display_def` group in
`cakeml/compiler/backend/presLangScript.sml`. The generic assembly payloads
and String-backed display tree need source correspondence review; the
explorer driver does not yet execute this module. -/
namespace Flapjack.Compiler.Backend.PresLang.Stack
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend
open Flapjack.Compiler.Backend.PresLang.Hex
open Flapjack.Compiler.Encoders.Asm

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

/-- Convert the width-indexed source carrier to the corresponding generic
stack carrier using the checked assembly payload codecs. -/
def fromHol {width : Nat} [NeZero width] (p : StackLang.HolProg width) : StackLang.ProgM (BitVec width) :=
  StackLang.Prog.map HolInst.toWordLangInst id HolRegImm.toWordRegImm id id HolAddr.toWordLangAddr id p

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def numbers (name : String) (ns : List Nat) : DisplayExpr := item name (ns.map number)
private def label (names : Spt MlString) (n : Nat) : DisplayExpr := .string (Clos.attachName names (some n))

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

/-- Byte-range of a resolved label. -/
private theorem label_ranged (names : Spt MlString) (n : Nat) :
    DisplayExprRanged (label names n) := by
  simp only [label, DisplayExprRanged]
  exact Clos.holMlStringWitness_attachName names (some n)

/-- Original `store_name_to_display_def` (`presLangScript.sml:1102`): the stack
    store name.  HOL's `store_name` is monomorphic and its only payload is the
    fixed 5-bit `Temp` field, rendered by `item_with_word`.  The labels are
    anonymous `mlstring`s (empty-list qualifier) and
    `holMlStringWitness_storeNameToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "store_name_to_display_def" 1102
  (names_as_string := []) (names_as_string_boundary := [])]
def storeNameToDisplay : StackLang.StoreName → DisplayExpr
  | .nextFree => .string "NextFree" | .endOfHeap => .string "EndOfHeap"
  | .triggerGC => .string "TriggerGC" | .heapLength => .string "HeapLength"
  | .progStart => .string "ProgStart" | .bitmapBase => .string "BitmapBase"
  | .currHeap => .string "CurrHeap" | .otherHeap => .string "OtherHeap"
  | .allocSize => .string "AllocSize" | .globals => .string "Globals"
  | .globReal => .string "GlobReal" | .handler => .string "Handler"
  | .genStart => .string "GenStart" | .codeBuffer => .string "CodeBuffer"
  | .codeBufferEnd => .string "CodeBufferEnd" | .bitmapBuffer => .string "BitmapBuffer"
  | .bitmapBufferEnd => .string "BitmapBufferEnd" | .temp w => itemWithWord "Temp" w

/-- Byte-range witness for `storeNameToDisplay`: the ASCII labels and the
    byte-rangeable `Temp` word rendering. -/
theorem holMlStringWitness_storeNameToDisplay (st : StackLang.StoreName) :
    DisplayExprRanged (storeNameToDisplay st) := by
  cases st
  all_goals
    first
    | (simp only [storeNameToDisplay, DisplayExprRanged]
       decide)
    | (simp only [storeNameToDisplay, itemWithWord, DisplayExprRanged]
       refine ⟨by decide, ?_⟩
       intro child hc
       rw [List.mem_singleton] at hc
       rw [hc]
       exact holMlStringWitness_wordToDisplay _)

/-- Original `stack_seqs_def` (`presLangScript.sml:1124`): the `Seq` spine as
    an `app_list` of its nodes, `Append` for `Seq` and `List [z]` otherwise. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "stack_seqs_def"]
def stackSeqs : StackLang.ProgM α → AppList (StackLang.ProgM α)
  | .seq x y => .append (stackSeqs x) (stackSeqs y)
  | z => .list [z]

mutual
/-- Render StackLang, preserving the source's depth and list fuel. -/
def program [CakeDisplayWord α] : Nat → Spt MlString → StackLang.ProgM α → DisplayExpr
  | 0, _, _ => .string "..."
  | fuel + 1, names, p => match p with
    | .skip => .string "skip"
    | .inst i => Asm.instruction i
    | .get n s => .tuple [number n, .string "<-", storeNameToDisplay s]
    | .set s n => .tuple [storeNameToDisplay s, .string "<-", number n]
    | .opCurrHeap op a b => .tuple [number a, .string ":=", .string "CurrHeap", Asm.binop op, number b]
    | .call ret dest handler => item "call" [
        match ret with
        | none => .string "tail"
        | some (body, reg, s, n) => item "returning" [number reg, label names s, number n, program fuel names body],
        match dest with
        | .inl n => item "direct" [label names n]
        | .inr n => numbers "reg" [n],
        match handler with
        | none => .string "no_handler"
        | some (body, s, n) => item "handler" [label names s, number n, program fuel names body]]
    | .seq a b => .list (.string "seq" ::
        programList fuel names (appListAppend (.append (stackSeqs a) (stackSeqs b))))
    | .ite cmp n r a b => item "if" [.tuple [Asm.comparison cmp, number n, Asm.regImm r],
        program fuel names a, program fuel names b]
    | .loop p => item "loop" [program fuel names p]
    | .jumpLower a b c => numbers "jump_lower" [a,b,c]
    | .alloc n => numbers "alloc" [n]
    | .storeConsts a b _ => numbers "store_consts" [a,b]
    | .raise n => numbers "raise" [n] | .ret n => numbers "return" [n]
    | .break n => numbers "break" [n] | .continue n => numbers "continue" [n]
    | .ffi name a b c d e => item "ffi" (.string (Source.byteString name) :: [a,b,c,d,e].map number)
    | .tick => .string "tick"
    | .locValue a b c => item "loc_value" [number a, label names b, number c]
    | .install a b c d e => numbers "install" [a,b,c,d,e]
    | .shMemOp op n addr => item "sh_mem" [Asm.memoryOp op, number n, Asm.address addr]
    | .codeBufferWrite a b => numbers "code_buffer_write" [a,b]
    | .dataBufferWrite a b => numbers "data_buffer_write" [a,b]
    | .rawCall n => item "raw_call" [label names n]
    | .stackAlloc n => numbers "stack_alloc" [n]
    | .stackFree n => numbers "stack_free" [n]
    | .stackStore n m => .tuple [.string ("stack[" ++
        toStringOfBytes (numToHexMlstring n) ++ "] := " ++ toString m)]
    | .stackStoreAny n m => .tuple [.string ("stack[var " ++ toString n ++ "] := " ++ toString m)]
    | .stackLoad n m => .tuple [.string (toString n ++ " := stack[" ++
        toStringOfBytes (numToHexMlstring m) ++ "]")]
    | .stackLoadAny n m => .tuple [.string (toString n ++ " := stack[var " ++ toString m ++ "]")]
    | .stackGetSize n => numbers "stack_get_size" [n]
    | .stackSetSize n => numbers "stack_set_size" [n]
    | .bitmapLoad n m => .tuple [.string (toString n ++ " := bitmap[" ++
        toStringOfBytes (numToHexMlstring m) ++ "]")]
    | .halt n => numbers "halt" [n]

private def programList [CakeDisplayWord α] : Nat → Spt MlString → List (StackLang.ProgM α) → List DisplayExpr
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, names, p :: ps => program fuel names p :: programList fuel names ps
end

/-- Byte-range of every StackLang program printer at a single display fuel:
    the program and its list rendering. -/
private theorem program_ranged_aux {α : Type} [CakeDisplayWord α] (fuel : Nat) :
    (∀ (names : Spt MlString) (p : StackLang.ProgM α),
      DisplayExprRanged (program fuel names p)) ∧
    (∀ (names : Spt MlString) (xs : List (StackLang.ProgM α)) (d : DisplayExpr),
      d ∈ programList fuel names xs → DisplayExprRanged d) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro names p
      simp only [program, DisplayExprRanged]
      decide
    · intro names xs d hd
      simp only [programList] at hd
      exact absurd hd (by simp)
  | succ f ih =>
    obtain ⟨ihp, ihl⟩ := ih
    refine ⟨?_, ?_⟩
    · intro names p
      cases p with
      | skip =>
        simp only [program, DisplayExprRanged]
        decide
      | inst i =>
        simp only [program]
        exact Asm.holMlStringWitness_asmInstToDisplay i
      | get n s =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_storeNameToDisplay s
      | set s n =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact holMlStringWitness_storeNameToDisplay s
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged n
      | opCurrHeap op a b =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged a
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Asm.holMlStringWitness_asmBinopToDisplay op
        rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged b
      | call ret dest handler =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · cases ret with
          | none =>
            simp only [DisplayExprRanged]
            decide
          | some r =>
            obtain ⟨body, reg, s, n⟩ := r
            simp only [DisplayExprRanged]
            refine ⟨by decide, ?_⟩
            intro c hc2
            rcases List.mem_cons.mp hc2 with rfl | hc2
            · exact number_ranged reg
            rcases List.mem_cons.mp hc2 with rfl | hc2
            · exact label_ranged names s
            rcases List.mem_cons.mp hc2 with rfl | hc2
            · exact number_ranged n
            rw [List.mem_singleton] at hc2
            rw [hc2]
            exact ihp names body
        rcases List.mem_cons.mp hc with rfl | hc
        · cases dest with
          | inl n =>
            simp only [DisplayExprRanged]
            refine ⟨by decide, ?_⟩
            intro c hc2
            rw [List.mem_singleton] at hc2
            rw [hc2]
            exact label_ranged names n
          | inr n =>
            exact numbers_ranged "reg" (by decide) [n]
        rw [List.mem_singleton] at hc
        rw [hc]
        cases handler with
        | none =>
          simp only [DisplayExprRanged]
          decide
        | some h =>
          obtain ⟨body, s, n⟩ := h
          simp only [DisplayExprRanged]
          refine ⟨by decide, ?_⟩
          intro c hc2
          rcases List.mem_cons.mp hc2 with rfl | hc2
          · exact label_ranged names s
          rcases List.mem_cons.mp hc2 with rfl | hc2
          · exact number_ranged n
          rw [List.mem_singleton] at hc2
          rw [hc2]
          exact ihp names body
      | seq a b =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        exact ihl names (appListAppend (.append (stackSeqs a) (stackSeqs b))) child hc
      | ite cmp n r a b =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          intro c hc2
          rcases List.mem_cons.mp hc2 with rfl | hc2
          · exact Asm.holMlStringWitness_asmCmpToDisplay cmp
          rcases List.mem_cons.mp hc2 with rfl | hc2
          · exact number_ranged n
          rw [List.mem_singleton] at hc2
          rw [hc2]
          exact Asm.holMlStringWitness_asmRegImmToDisplay r
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ihp names a
        rw [List.mem_singleton] at hc
        rw [hc]
        exact ihp names b
      | loop p =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        exact ihp names p
      | jumpLower a b c =>
        simp only [program]
        exact numbers_ranged "jump_lower" (by decide) [a, b, c]
      | alloc n =>
        simp only [program]
        exact numbers_ranged "alloc" (by decide) [n]
      | storeConsts a b _ =>
        simp only [program]
        exact numbers_ranged "store_consts" (by decide) [a, b]
      | raise n =>
        simp only [program]
        exact numbers_ranged "raise" (by decide) [n]
      | ret n =>
        simp only [program]
        exact numbers_ranged "return" (by decide) [n]
      | «break» n =>
        simp only [program]
        exact numbers_ranged "break" (by decide) [n]
      | «continue» n =>
        simp only [program]
        exact numbers_ranged "continue" (by decide) [n]
      | ffi name a b c d e =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          exact Source.nameRanged_byteString name
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hc
        exact number_ranged n
      | tick =>
        simp only [program, DisplayExprRanged]
        decide
      | locValue a b c =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged a
        rcases List.mem_cons.mp hc with rfl | hc
        · exact label_ranged names b
        rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged c
      | install a b c d e =>
        simp only [program]
        exact numbers_ranged "install" (by decide) [a, b, c, d, e]
      | shMemOp op n addr =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Asm.holMlStringWitness_asmMemOpToDisplay op
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        rw [List.mem_singleton] at hc
        rw [hc]
        exact Asm.holMlStringWitness_asmAddrToDisplay addr
      | codeBufferWrite a b =>
        simp only [program]
        exact numbers_ranged "code_buffer_write" (by decide) [a, b]
      | dataBufferWrite a b =>
        simp only [program]
        exact numbers_ranged "data_buffer_write" (by decide) [a, b]
      | rawCall n =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        exact label_ranged names n
      | stackAlloc n =>
        simp only [program]
        exact numbers_ranged "stack_alloc" (by decide) [n]
      | stackFree n =>
        simp only [program]
        exact numbers_ranged "stack_free" (by decide) [n]
      | stackStore n m =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        have h1 : Flapjack.Pancake.PanLang.NameRanged
            ("stack[" ++ toStringOfBytes (numToHexMlstring n)) :=
          Flapjack.Pancake.PanLang.nameRanged_append (by decide)
            (nameRanged_toStringOfBytes_numToHexMlstring n)
        have h2 : Flapjack.Pancake.PanLang.NameRanged
            ("stack[" ++ toStringOfBytes (numToHexMlstring n) ++ "] := ") :=
          Flapjack.Pancake.PanLang.nameRanged_append h1 (by decide)
        exact Flapjack.Pancake.PanLang.nameRanged_append h2
          (Flapjack.Pancake.PanLang.nameRanged_toString m)
      | stackStoreAny n m =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        have h1 : Flapjack.Pancake.PanLang.NameRanged
            ("stack[var " ++ toString n) :=
          Flapjack.Pancake.PanLang.nameRanged_append (by decide)
            (Flapjack.Pancake.PanLang.nameRanged_toString n)
        have h2 : Flapjack.Pancake.PanLang.NameRanged
            ("stack[var " ++ toString n ++ "] := ") :=
          Flapjack.Pancake.PanLang.nameRanged_append h1 (by decide)
        exact Flapjack.Pancake.PanLang.nameRanged_append h2
          (Flapjack.Pancake.PanLang.nameRanged_toString m)
      | stackLoad n m =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        have h1 : Flapjack.Pancake.PanLang.NameRanged
            (toString n ++ " := stack[") :=
          Flapjack.Pancake.PanLang.nameRanged_append
            (Flapjack.Pancake.PanLang.nameRanged_toString n) (by decide)
        have h2 : Flapjack.Pancake.PanLang.NameRanged
            (toString n ++ " := stack[" ++ toStringOfBytes (numToHexMlstring m)) :=
          Flapjack.Pancake.PanLang.nameRanged_append h1
            (nameRanged_toStringOfBytes_numToHexMlstring m)
        exact Flapjack.Pancake.PanLang.nameRanged_append h2 (by decide)
      | stackLoadAny n m =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        have h1 : Flapjack.Pancake.PanLang.NameRanged
            (toString n ++ " := stack[var ") :=
          Flapjack.Pancake.PanLang.nameRanged_append
            (Flapjack.Pancake.PanLang.nameRanged_toString n) (by decide)
        have h2 : Flapjack.Pancake.PanLang.NameRanged
            (toString n ++ " := stack[var " ++ toString m) :=
          Flapjack.Pancake.PanLang.nameRanged_append h1
            (Flapjack.Pancake.PanLang.nameRanged_toString m)
        exact Flapjack.Pancake.PanLang.nameRanged_append h2 (by decide)
      | stackGetSize n =>
        simp only [program]
        exact numbers_ranged "stack_get_size" (by decide) [n]
      | stackSetSize n =>
        simp only [program]
        exact numbers_ranged "stack_set_size" (by decide) [n]
      | bitmapLoad n m =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        have h1 : Flapjack.Pancake.PanLang.NameRanged
            (toString n ++ " := bitmap[") :=
          Flapjack.Pancake.PanLang.nameRanged_append
            (Flapjack.Pancake.PanLang.nameRanged_toString n) (by decide)
        have h2 : Flapjack.Pancake.PanLang.NameRanged
            (toString n ++ " := bitmap[" ++ toStringOfBytes (numToHexMlstring m)) :=
          Flapjack.Pancake.PanLang.nameRanged_append h1
            (nameRanged_toStringOfBytes_numToHexMlstring m)
        exact Flapjack.Pancake.PanLang.nameRanged_append h2 (by decide)
      | halt n =>
        simp only [program]
        exact numbers_ranged "halt" (by decide) [n]
    · intro names xs d hd
      cases xs with
      | nil =>
        simp only [programList] at hd
        exact absurd hd (by simp)
      | cons x xs =>
        simp only [programList, List.mem_cons] at hd
        rcases hd with rfl | hd
        · exact ihp names x
        · exact ihl names xs d hd

/-- Original `stack_prog_to_display_def` (`presLangScript.sml:1146`): the
    StackLang program at the given display fuel. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "stack_prog_to_display_def" 1146
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def stackProgToDisplay [CakeDisplayWord α] (fuel : Nat) (names : Spt MlString)
    (p : StackLang.ProgM α) : DisplayExpr :=
  program fuel names p

/-- Byte-range witness for `stackProgToDisplay`. -/
theorem holMlStringWitness_stackProgToDisplay {α : Type} [CakeDisplayWord α] (fuel : Nat)
    (names : Spt MlString) (p : StackLang.ProgM α) :
    DisplayExprRanged (stackProgToDisplay fuel names p) := by
  simpa only [stackProgToDisplay] using (program_ranged_aux (α := α) fuel).1 names p

/-- The reviewed `CakeDisplayWord` instance used by `stackProgToDisplay`. -/
theorem holCakeDisplayWordWitness_stackProgToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Original `stack_fun_to_display_def` (`presLangScript.sml:1246`): a StackLang
    function is its `func` tag, its resolved name and its body at the original
    one-billion-step display fuel. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "stack_fun_to_display_def" 1246
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def stackFunToDisplay [CakeDisplayWord α] (names : Spt MlString)
    (f : Nat × StackLang.ProgM α) : DisplayExpr :=
  .tuple [.string "func", label names f.1, program 1000000000 names f.2]

/-- Byte-range witness for `stackFunToDisplay`. -/
theorem holMlStringWitness_stackFunToDisplay {α : Type} [CakeDisplayWord α]
    (names : Spt MlString) (f : Nat × StackLang.ProgM α) :
    DisplayExprRanged (stackFunToDisplay names f) := by
  obtain ⟨fn, body⟩ := f
  simp only [stackFunToDisplay, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    decide
  rcases List.mem_cons.mp hc with rfl | hc
  · exact label_ranged names fn
  rw [List.mem_singleton] at hc
  rw [hc]
  exact (program_ranged_aux (α := α) 1000000000).1 names body

/-- The reviewed `CakeDisplayWord` instance used by `stackFunToDisplay`. -/
theorem holCakeDisplayWordWitness_stackFunToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Render stack functions with CakeML's one-billion-step display fuel. -/
def functions [CakeDisplayWord α] (names : Spt MlString) (fs : List (Nat × StackLang.ProgM α)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (stackFunToDisplay names f))) fs

/-- Convert byte-valued display characters to their original bytes. -/
def functionBytes [CakeDisplayWord α] (names : Spt MlString) (fs : List (Nat × StackLang.ProgM α)) : List HolChar :=
  (functions names fs).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `stack_to_strs_def` (`presLangScript.sml:1564`): render the StackLang
    functions with CakeML's two-newline separator. The separator and every
    payload are rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_stackToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "stack_to_strs_def" 1564
  (str_tree_as_strings)]
def stackToStrs [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × StackLang.ProgM α)) : List String :=
  functions names fs


/-- Byte-range witness for `stackToStrs`: every rendered function tree. -/
theorem holStrTreeWitness_stackToStrs {α : Type} [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × StackLang.ProgM α)) :
    ∀ f ∈ fs, DisplayStrTreeRanged (displayToStrTree (stackFunToDisplay names f)) := by
  intro f hf
  exact displayToStrTree_ranged (holMlStringWitness_stackFunToDisplay names f)
end Flapjack.Compiler.Backend.PresLang.Stack
