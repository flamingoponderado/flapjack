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

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def numbers (name : String) (ns : List Nat) : DisplayExpr := item name (ns.map number)
private def tupleNums (ns : List Nat) : DisplayExpr := .tuple (ns.map number)
private def optional (f : α → DisplayExpr) : Option α → DisplayExpr
  | none => .string "none"
  | some x => item "some" [f x]
private def cutsets (s : WordLangCutsetsHOL) : DisplayExpr := Data.numSetsToDisplay s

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

/-- Byte-range of the live-set pair. -/
private theorem cutsets_ranged (s : WordLangCutsetsHOL) :
    DisplayExprRanged (cutsets s) := by
  simp only [cutsets]
  exact Data.holMlStringWitness_numSetsToDisplay s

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
theorem holMlStringWitness_wordExpToDisplay {α : Type u_1} [CakeDisplayWord α]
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
    | .loop live body after =>
        item "Loop" [Data.numSetToDisplay live, program fuel names body,
          Data.numSetToDisplay after]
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

/-- Byte-range of a printed-number tuple. -/
private theorem tupleNums_ranged (ns : List Nat) :
    DisplayExprRanged (.tuple (ns.map number)) := by
  simp only [DisplayExprRanged]
  intro child hc
  rw [List.mem_map] at hc
  obtain ⟨n, -, rfl⟩ := hc
  exact number_ranged n

/-- Byte-range of the `move` case's assignment list. -/
private theorem moves_ranged (moves : List (Nat × Nat)) :
    DisplayExprRanged (.tuple (moves.map fun p =>
      .tuple [number p.1, .string ":=", number p.2])) := by
  simp only [DisplayExprRanged]
  intro child hc
  rw [List.mem_map] at hc
  obtain ⟨p, -, rfl⟩ := hc
  simp only [DisplayExprRanged]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact number_ranged p.1
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    decide
  rw [List.mem_singleton] at hc
  rw [hc]
  exact number_ranged p.2

/-- Byte-range of the `store_consts` flag/word list. -/
private theorem storeConsts_ranged {α : Type u_1} [CakeDisplayWord α] (ws : List (Bool × α)) :
    DisplayExprRanged (.tuple (ws.map fun p =>
      .tuple [.string (if p.1 then "True" else "False"), wordToDisplay p.2])) := by
  simp only [DisplayExprRanged]
  intro child hc
  rw [List.mem_map] at hc
  obtain ⟨p, -, rfl⟩ := hc
  simp only [DisplayExprRanged]
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · cases p.1 with
    | true =>
      simp only [DisplayExprRanged]
      decide
    | false =>
      simp only [DisplayExprRanged]
      decide
  rw [List.mem_singleton] at hc
  rw [hc]
  exact holMlStringWitness_wordToDisplay p.2

/-- Byte-range of every WordLang program printer at a single display fuel: the
    program, its list rendering, and both handler printers. -/
private theorem program_ranged_aux {α : Type u_1} [CakeDisplayWord α] (fuel : Nat) :
    (∀ (names : Spt MlString) (p : WordLangProgHOL α),
      DisplayExprRanged (program fuel names p)) ∧
    (∀ (names : Spt MlString) (xs : List (WordLangProgHOL α)) (d : DisplayExpr),
      d ∈ programList fuel names xs → DisplayExprRanged d) ∧
    (∀ (names : Spt MlString)
      (r : Option (List Nat × WordLangCutsetsHOL × WordLangProgHOL α × Nat × Nat)),
      DisplayExprRanged (returnHandler fuel names r)) ∧
    (∀ (names : Spt MlString) (e : Option (Nat × WordLangProgHOL α × Nat × Nat)),
      DisplayExprRanged (exceptionHandler fuel names e)) := by
  induction fuel with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro names p
      simp only [program, DisplayExprRanged]
      decide
    · intro names xs d hd
      simp only [programList] at hd
      exact absurd hd (by simp)
    · intro names r
      cases r with
      | none =>
        simp only [returnHandler, DisplayExprRanged]
        decide
      | some p =>
        simp only [returnHandler, DisplayExprRanged]
        decide
    · intro names e
      cases e with
      | none =>
        simp only [exceptionHandler, DisplayExprRanged]
        decide
      | some p =>
        simp only [exceptionHandler, DisplayExprRanged]
        decide
  | succ f ih =>
    obtain ⟨ihp, ihl, ihr, ihe⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro names p
      cases p with
      | skip =>
        simp only [program, DisplayExprRanged]
        decide
      | move priority moves =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged priority
        rw [List.mem_singleton] at hc
        rw [hc]
        exact moves_ranged moves
      | inst i =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        exact Asm.holMlStringWitness_asmInstToDisplay i
      | assign n e =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_wordExpToDisplay e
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
        exact store_ranged s
      | set s e =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact store_ranged s
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_wordExpToDisplay e
      | store e n =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rcases List.mem_cons.mp hc with rfl | hc
        · exact holMlStringWitness_wordExpToDisplay e
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged n
      | shareInst op n e =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Asm.holMlStringWitness_asmMemOpToDisplay op
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_wordExpToDisplay e
      | mustTerminate p =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        exact ihp names p
      | call ret target args handler =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ihr names ret
        rcases List.mem_cons.mp hc with rfl | hc
        · cases target with
          | none =>
            simp only [optional, DisplayExprRanged]
            decide
          | some n =>
            simp only [optional, item, DisplayExprRanged]
            refine ⟨by decide, ?_⟩
            intro c hc3
            rw [List.mem_singleton] at hc3
            rw [hc3]
            simp only [DisplayExprRanged]
            exact Clos.holMlStringWitness_attachName names (some n)
        rcases List.mem_cons.mp hc with rfl | hc
        · exact tupleNums_ranged args
        rw [List.mem_singleton] at hc
        rw [hc]
        exact ihe names handler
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
      | seq a b =>
        simp only [program, DisplayExprRanged]
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        exact ihl names (seqs a (seqs b [])) child hc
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
      | loop live body after =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact Data.holMlStringWitness_numSetToDisplay live
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ihp names body
        rw [List.mem_singleton] at hc
        rw [hc]
        exact Data.holMlStringWitness_numSetToDisplay after
      | alloc n live =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        rw [List.mem_singleton] at hc
        rw [hc]
        exact cutsets_ranged live
      | storeConsts a b c d ws =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged a
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged b
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged c
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged d
        rw [List.mem_singleton] at hc
        rw [hc]
        exact storeConsts_ranged ws
      | raise n =>
        simp only [program]
        exact numbers_ranged "raise" (by decide) [n]
      | «break» n =>
        simp only [program]
        exact numbers_ranged "break" (by decide) [n]
      | «continue» n =>
        simp only [program]
        exact numbers_ranged "continue" (by decide) [n]
      | «return» n vs =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged n
        rw [List.mem_singleton] at hc
        rw [hc]
        exact tupleNums_ranged vs
      | tick =>
        simp only [program, DisplayExprRanged]
        decide
      | locValue a b =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          exact Clos.holMlStringWitness_attachName names (some a)
        rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged b
      | install a b c d live =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged a
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged b
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged c
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged d
        rw [List.mem_singleton] at hc
        rw [hc]
        exact cutsets_ranged live
      | codeBufferWrite a b =>
        simp only [program]
        exact numbers_ranged "code_buffer_write" (by decide) [a, b]
      | dataBufferWrite a b =>
        simp only [program]
        exact numbers_ranged "data_buffer_write" (by decide) [a, b]
      | ffi name a b c d live =>
        simp only [program, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          exact Source.nameRanged_byteString name
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged a
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged b
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged c
        rcases List.mem_cons.mp hc with rfl | hc
        · exact number_ranged d
        rw [List.mem_singleton] at hc
        rw [hc]
        exact cutsets_ranged live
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
    · intro names r
      cases r with
      | none =>
        simp only [returnHandler, DisplayExprRanged]
        decide
      | some p =>
        obtain ⟨vs, live, prog, n, m⟩ := p
        simp only [returnHandler, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        intro c hc2
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · exact tupleNums_ranged vs
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · exact cutsets_ranged live
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · exact ihp names prog
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · simp only [DisplayExprRanged]
          exact Clos.holMlStringWitness_attachName names (some n)
        rw [List.mem_singleton] at hc2
        rw [hc2]
        exact number_ranged m
    · intro names e
      cases e with
      | none =>
        simp only [exceptionHandler, DisplayExprRanged]
        decide
      | some p =>
        obtain ⟨n, prog, l, m⟩ := p
        simp only [exceptionHandler, item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro child hc
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        intro c hc2
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · exact number_ranged n
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · exact ihp names prog
        rcases List.mem_cons.mp hc2 with rfl | hc2
        · simp only [DisplayExprRanged]
          exact Clos.holMlStringWitness_attachName names (some l)
        rw [List.mem_singleton] at hc2
        rw [hc2]
        exact number_ranged m

/-- Original `word_prog_to_display_def` (`presLangScript.sml:1351`): the WordLang
    program at the given display fuel. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_prog_to_display_def" 1351
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def wordProgToDisplay [CakeDisplayWord α] (fuel : Nat) (names : Spt MlString)
    (p : WordLangProgHOL α) : DisplayExpr :=
  program fuel names p

/-- Byte-range witness for `wordProgToDisplay`. -/
theorem holMlStringWitness_wordProgToDisplay {α : Type u_1} [CakeDisplayWord α] (fuel : Nat)
    (names : Spt MlString) (p : WordLangProgHOL α) :
    DisplayExprRanged (wordProgToDisplay fuel names p) := by
  simpa only [wordProgToDisplay] using (program_ranged_aux (α := α) fuel).1 names p

/-- The reviewed `CakeDisplayWord` instance used by `wordProgToDisplay`. -/
theorem holCakeDisplayWordWitness_wordProgToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Original `word_fun_to_display_def` (`presLangScript.sml:1456`): a WordLang
    function is its `func` tag, its resolved name, its even-numbered argument
    registers and its body at the original one-billion-step display fuel. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_fun_to_display_def" 1456
  (names_as_string := []) (names_as_string_boundary := []) (cake_display_word := [α])]
def wordFunToDisplay [CakeDisplayWord α] (names : Spt MlString)
    (f : Nat × Nat × WordLangProgHOL α) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    tupleNums ((List.range f.2.1).map (2 * ·)), program 1000000000 names f.2.2]

/-- Byte-range witness for `wordFunToDisplay`. -/
theorem holMlStringWitness_wordFunToDisplay {α : Type u_1} [CakeDisplayWord α]
    (names : Spt MlString) (f : Nat × Nat × WordLangProgHOL α) :
    DisplayExprRanged (wordFunToDisplay names f) := by
  obtain ⟨fn, argc, body⟩ := f
  simp only [wordFunToDisplay, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    decide
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    exact Clos.holMlStringWitness_attachName names (some fn)
  rcases List.mem_cons.mp hc with rfl | hc
  · exact tupleNums_ranged _
  rw [List.mem_singleton] at hc
  rw [hc]
  exact (program_ranged_aux (α := α) 1000000000).1 names body

/-- The reviewed `CakeDisplayWord` instance used by `wordFunToDisplay`. -/
theorem holCakeDisplayWordWitness_wordFunToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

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
    functions with CakeML's two-newline separator. The separator and every
    payload are rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_wordToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_to_strs_def" 1557
  (str_tree_as_strings)]
def wordToStrs [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × Nat × WordLangProgHOL α)) : List String :=
  functions names fs


/-- Byte-range witness for `wordToStrs`: every rendered function tree. -/
theorem holStrTreeWitness_wordToStrs {α : Type} [CakeDisplayWord α] (names : Spt MlString)
    (fs : List (Nat × Nat × WordLangProgHOL α)) :
    ∀ f ∈ fs, DisplayStrTreeRanged (displayToStrTree (wordFunToDisplay names f)) := by
  intro f hf
  exact displayToStrTree_ranged (holMlStringWitness_wordFunToDisplay names f)
end Flapjack.Compiler.Backend.PresLang.Word
