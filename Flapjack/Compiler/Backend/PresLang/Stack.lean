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

/-- Convert the width-indexed source carrier to the corresponding generic
stack carrier using the checked assembly payload codecs. -/
def fromHol {width : Nat} [NeZero width] (p : StackLang.HolProg width) : StackLang.ProgM (BitVec width) :=
  StackLang.Prog.map HolInst.toWordLangInst id HolRegImm.toWordRegImm id id HolAddr.toWordLangAddr id p

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def numbers (name : String) (ns : List Nat) : DisplayExpr := item name (ns.map number)
private def label (names : Spt MlString) (n : Nat) : DisplayExpr := .string (Clos.attachName names (some n))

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

/-- Flatten nested sequence nodes without repeated concatenation. -/
def seqs (p : StackLang.ProgM α) (tail : List (StackLang.ProgM α)) : List (StackLang.ProgM α) :=
  match p with
  | .seq a b => seqs a (seqs b tail)
  | _ => p :: tail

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
    | .seq a b => .list (.string "seq" :: programList fuel names (seqs a (seqs b [])))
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

/-- HOL `stack_prog_to_display_def` (`presLangScript.sml:1146`): the StackLang
    program at the given display fuel.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def stackProgToDisplay [CakeDisplayWord α] (fuel : Nat) (names : Spt MlString)
    (p : StackLang.ProgM α) : DisplayExpr :=
  program fuel names p

/-- HOL `stack_fun_to_display_def` (`presLangScript.sml:1246`): a StackLang
function is its `func` tag, its resolved name and its body at the original
one-billion-step display fuel. -/
def stackFunToDisplay [CakeDisplayWord α] (names : Spt MlString)
    (f : Nat × StackLang.ProgM α) : DisplayExpr :=
  .tuple [.string "func", label names f.1, program 1000000000 names f.2]

/-- Render stack functions with CakeML's one-billion-step display fuel. -/
def functions [CakeDisplayWord α] (names : Spt MlString) (fs : List (Nat × StackLang.ProgM α)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (stackFunToDisplay names f))) fs

/-- Convert byte-valued display characters to their original bytes. -/
def functionBytes [CakeDisplayWord α] (names : Spt MlString) (fs : List (Nat × StackLang.ProgM α)) : List HolChar :=
  (functions names fs).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `stack_to_strs_def` (`presLangScript.sml:1564`): render the StackLang
    functions with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def stackToStrs [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × StackLang.ProgM α)) : List String :=
  functions names fs

end Flapjack.Compiler.Backend.PresLang.Stack
