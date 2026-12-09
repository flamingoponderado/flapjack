module

public import Flapjack.Compiler.Backend.PresLang.Asm
public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.PresLang.Data
public import Flapjack.Misc.AppList
public import Flapjack.Pancake.WordLang

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! WordLang explorer display following the `word_*_to_display_def` group in
`cakeml/compiler/backend/presLangScript.sml`. This uses the HOL-shaped
WordLang carrier with sparse cut sets, but the display tree uses Lean strings
instead of HOL `mlstring`; correspondence and explorer wiring remain open. -/
namespace Flapjack.Compiler.Backend.PresLang.Word
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def numbers (name : String) (ns : List Nat) : DisplayExpr := item name (ns.map number)
private def tupleNums (ns : List Nat) : DisplayExpr := .tuple (ns.map number)
private def optional (f : α → DisplayExpr) : Option α → DisplayExpr
  | none => .string "none"
  | some x => item "some" [f x]
private def cutsets (s : WordLangCutsetsHOL) : DisplayExpr := .tuple [Data.liveSet s.1, Data.liveSet s.2]

/-- Byte-range of a printed number: the ASCII decimal digits. -/
private theorem number_ranged (n : Nat) : DisplayExprRanged (number n) := by
  simp only [number, DisplayExprRanged]
  exact Flapjack.Pancake.PanLang.nameRanged_toString n

/-- Byte-range of the live-set pair. -/
private theorem cutsets_ranged (s : WordLangCutsetsHOL) :
    DisplayExprRanged (cutsets s) := by
  simp only [cutsets, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact Data.displayExprRanged_liveSet s.1
  rw [List.mem_singleton] at hc
  rw [hc]
  exact Data.displayExprRanged_liveSet s.2

/-- HOL `num_sets_to_display_def` (`presLangScript.sml:1345`): the pair of live
    sets as a two-element tuple.  Untagged for the module's `String`-versus-
    `mlstring` reason. -/
def numSetsToDisplay (s : WordLangCutsetsHOL) : DisplayExpr := cutsets s

/-- Display a store name, including its fixed-width temporary index. -/
def store : WordStoreHOL → DisplayExpr
  | .nextFree => .string "NextFree" | .endOfHeap => .string "EndOfHeap"
  | .triggerGC => .string "TriggerGC" | .heapLength => .string "HeapLength"
  | .progStart => .string "ProgStart" | .bitmapBase => .string "BitmapBase"
  | .currHeap => .string "CurrHeap" | .otherHeap => .string "OtherHeap"
  | .allocSize => .string "AllocSize" | .globals => .string "Globals"
  | .globReal => .string "GlobReal" | .handler => .string "Handler"
  | .genStart => .string "GenStart" | .codeBuffer => .string "CodeBuffer"
  | .codeBufferEnd => .string "CodeBufferEnd" | .bitmapBuffer => .string "BitmapBuffer"
  | .bitmapBufferEnd => .string "BitmapBufferEnd" | .temp w => itemWithWord "Temp" w

/-- Byte-range of a store-name rendering (the `store_name_to_display` shape at
    the WordLang store carrier). -/
private theorem store_ranged (s : WordStoreHOL) : DisplayExprRanged (store s) := by
  cases s
  all_goals
    first
    | (simp only [store, DisplayExprRanged]
       decide)
    | (simp only [store, itemWithWord, DisplayExprRanged]
       refine ⟨by decide, ?_⟩
       intro child hc
       rw [List.mem_singleton] at hc
       rw [hc]
       exact holMlStringWitness_wordToDisplay _)

/-- Display a WordLang expression. -/
def expression [CakeDisplayWord α] : WordLangExpHOL α → DisplayExpr
  | .const w => itemWithWord "Const" w
  | .var n => item "Var" [number n]
  | .lookup s => item "Lookup" [store s]
  | .load e => item "MemLoad" [expression e]
  | .op o es => item "Op" (Asm.binop o :: es.map expression)
  | .shift s a b => item "Shift" [Source.shift s, expression a, expression b]

/-- Original `word_exp_to_display_def` (`presLangScript.sml:1314`): the WordLang
    expression, the shared `expression` case function.  The labels are anonymous
    `mlstring`s (empty-list qualifier) and the word payloads use the reviewed
    `CakeDisplayWord` binder.  `holMlStringWitness_wordExpToDisplay` proves the
    tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_exp_to_display_def" 1314
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def wordExpToDisplay [CakeDisplayWord α] (e : WordLangExpHOL α) : DisplayExpr := expression e

/-- Byte-range witness for `wordExpToDisplay`, by the nested induction of the
    expression carrier: every operand list is handled through its own motive. -/
theorem holMlStringWitness_wordExpToDisplay {α : Type} [CakeDisplayWord α]
    (e : WordLangExpHOL α) : DisplayExprRanged (wordExpToDisplay e) := by
  refine WordLangExpHOL.rec
    (motive_1 := fun e => DisplayExprRanged (wordExpToDisplay e))
    (motive_2 := fun es => ∀ d ∈ es.map expression, DisplayExprRanged d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro w
    simp only [wordExpToDisplay, expression, itemWithWord, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_wordToDisplay w
  · intro n
    simp only [wordExpToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact number_ranged n
  · intro s
    simp only [wordExpToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact store_ranged s
  · intro address ih
    simp only [wordExpToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact ih
  · intro operator args ih
    simp only [wordExpToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Asm.holMlStringWitness_asmBinopToDisplay operator
    exact ih child hc
  · intro operator left right ihleft ihright
    simp only [wordExpToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Source.holMlStringWitness_shiftToDisplay operator
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihleft
    rw [List.mem_singleton] at hc
    rw [hc]
    exact ihright
  · intro d hd
    rw [List.map_nil] at hd
    exact absurd hd (by simp)
  · intro head tail ihhead ihtail d hd
    rw [List.map_cons, List.mem_cons] at hd
    rcases hd with rfl | hd
    · exact ihhead
    · exact ihtail d hd

/-- The reviewed `CakeDisplayWord` instance used by `wordExpToDisplay`. -/
theorem holCakeDisplayWordWitness_wordExpToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Flatten nested sequence nodes in execution order. -/
def seqs (p : WordLangProgHOL α) (tail : List (WordLangProgHOL α)) : List (WordLangProgHOL α) :=
  match p with
  | .seq a b => seqs a (seqs b tail)
  | _ => p :: tail

/-- Original `word_seqs_def` (`presLangScript.sml:1297`): the `Seq` spine as
    an `app_list` of its nodes, `Append` for `Seq` and `List [z]` otherwise. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_seqs_def"]
def wordSeqs : WordLangProgHOL α → AppList (WordLangProgHOL α)
  | .seq x y => .append (wordSeqs x) (wordSeqs y)
  | z => .list [z]

mutual
/-- Display a program using the original depth and list fuel semantics. -/
def program [CakeDisplayWord α] : Nat → Spt MlString → WordLangProgHOL α → DisplayExpr
  | 0, _, _ => .string "..."
  | fuel + 1, names, p => match p with
    | .skip => .string "skip"
    | .move priority moves => item "move" [number priority,
        .tuple (moves.map (fun (a,b) => .tuple [number a, .string ":=", number b]))]
    | .inst i => item "inst" [Asm.instruction i]
    | .assign n e => .tuple [number n, .string ":=", expression e]
    | .get n s => .tuple [number n, .string "<-", store s]
    | .set s e => .tuple [store s, .string "<-", expression e]
    | .store e n => .tuple [.string "mem", expression e, .string ":=", number n]
    | .shareInst op n e => .tuple [.string "share_mem", Asm.memoryOp op, number n, expression e]
    | .mustTerminate p => item "must_terminate" [program fuel names p]
    | .call ret target args handler => item "call" [returnHandler fuel names ret,
        optional (fun n => .string (Clos.attachName names (some n))) target,
        tupleNums args, exceptionHandler fuel names handler]
    | .opCurrHeap op a b => .tuple [number a, .string ":=", .string "CurrHeap", Asm.binop op, number b]
    | .seq a b => .list (.string "seq" :: programList fuel names (seqs a (seqs b [])))
    | .ite cmp n r a b => item "if" [.tuple [Asm.comparison cmp, number n, Asm.regImm r], program fuel names a, program fuel names b]
    | .loop live body after => item "Loop" [Data.liveSet live, program fuel names body, Data.liveSet after]
    | .alloc n live => item "alloc" [number n, cutsets live]
    | .storeConsts a b c d ws => item "store_consts" [number a, number b, number c, number d,
        .tuple (ws.map (fun (flag, w) => .tuple [.string (if flag then "True" else "False"), wordToDisplay w]))]
    | .raise n => numbers "raise" [n] | .break n => numbers "break" [n]
    | .continue n => numbers "continue" [n] | .return n vs => item "return" [number n, tupleNums vs]
    | .tick => .string "tick"
    | .locValue a b => item "loc_value" [.string (Clos.attachName names (some a)), number b]
    | .install a b c d live => item "install" [number a, number b, number c, number d, cutsets live]
    | .codeBufferWrite a b => numbers "code_buffer_write" [a,b]
    | .dataBufferWrite a b => numbers "data_buffer_write" [a,b]
    | .ffi name a b c d live => item "ffi" [.string (Source.byteString name), number a, number b, number c, number d, cutsets live]

private def programList [CakeDisplayWord α] : Nat → Spt MlString → List (WordLangProgHOL α) → List DisplayExpr
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, names, p :: ps => program fuel names p :: programList fuel names ps

private def returnHandler [CakeDisplayWord α] : Nat → Spt MlString →
    Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL α × Nat × Nat) → DisplayExpr
  | _, _, none => .string "tail"
  | 0, _, some _ => .string "..."
  | fuel + 1, names, some (vs, live, p, n, m) => item "returning" [.tuple [tupleNums vs,
      cutsets live, program fuel names p, .string (Clos.attachName names (some n)), number m]]

private def exceptionHandler [CakeDisplayWord α] : Nat → Spt MlString →
    Option (Nat × WordLangProgHOL α × Nat × Nat) → DisplayExpr
  | _, _, none => .string "no_handler"
  | 0, _, some _ => .string "..."
  | fuel + 1, names, some (n, p, l, m) => item "handler" [.tuple [number n,
      program fuel names p, .string (Clos.attachName names (some l)), number m]]
end

/-- HOL `word_prog_to_display_def` (`presLangScript.sml:1351`): the WordLang
    program at the given display fuel.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def wordProgToDisplay [CakeDisplayWord α] (fuel : Nat) (names : Spt MlString)
    (p : WordLangProgHOL α) : DisplayExpr :=
  program fuel names p

/-- HOL `word_fun_to_display_def` (`presLangScript.sml:1456`): a WordLang function
is its `func` tag, its resolved name, its even-numbered argument registers and its
body at the original one-billion-step display fuel. -/
def wordFunToDisplay [CakeDisplayWord α] (names : Spt MlString)
    (f : Nat × Nat × WordLangProgHOL α) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    tupleNums ((List.range f.2.1).map (2 * ·)), program 1000000000 names f.2.2]

/-- Render functions with even-numbered argument registers and Cake's
one-billion-step display fuel. -/
def functions [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × Nat × WordLangProgHOL α)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (wordFunToDisplay names f))) fs

/-- Encode byte-valued display text without UTF-8 expansion. -/
def functionBytes [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × Nat × WordLangProgHOL α)) : List HolChar :=
  (functions names fs).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `word_to_strs_def` (`presLangScript.sml:1557`): render the WordLang
    functions with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def wordToStrs [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × Nat × WordLangProgHOL α)) : List String :=
  functions names fs

end Flapjack.Compiler.Backend.PresLang.Word
