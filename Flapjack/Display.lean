module

public import Flapjack.Pancake.PanLang
public import Flapjack.Pancake.PanLang.Prog
public import Flapjack.Pancake.CrepLang
public import Flapjack.Pancake.LoopLang
public import Flapjack.NumSet
public import Flapjack.Compiler.Backend.PresLang.Hex
public import Flapjack.Misc.AppList
public import Flapjack.Misc.GeneratedSize

@[expose] public section

/-!
The small display-language boundary used by Pancake's pass printer.

This is the Lean counterpart of `displayLang$sExp` and the basic helpers in
`presLangScript.sml`.  Keeping the trace parameter explicit preserves the
shape of Cake's `Item (trace option) name children`, even though the first
ported Pancake helpers below all use `NONE`.
-/

namespace Flapjack

open Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Backend.PresLang.Hex

inductive DisplayTrace where
  | cons (trace : DisplayTrace) (number : Nat)
  | union (left right : DisplayTrace)
  | sourceLoc (startLine startColumn endLine endColumn : Nat)
  | none
  deriving Repr

inductive DisplayExpr where
  | item (trace : Option DisplayTrace) (name : String) (children : List DisplayExpr)
  | string (value : String)
  | tuple (children : List DisplayExpr)
  | list (children : List DisplayExpr)
  deriving Repr

/-- HOL `trace_size` (the generated size of `backend_common$trace`): one per
    constructor plus the payload sizes, with `num_size` the identity. -/
def displayTraceSize : DisplayTrace → Nat
  | .cons tra number => 1 + (displayTraceSize tra + number)
  | .union left right => 1 + (displayTraceSize left + displayTraceSize right)
  | .sourceLoc sr scc er ec => 1 + (sr + scc + er + ec)
  | .none => 1

/- HOL `sExp_size`/`sExp1_size` (the generated datatype sizes of
    `displayLang$sExp`): one per constructor plus the payload sizes, where
    `mlstring_size` is the byte length of the payload (the rendered `String`'s
    UTF-8 byte size) and `option_size tra_size` sizes the trace payload.
    `displayExprListSize` is the `sExp1_size` half of the same HOL definition. -/
mutual
/-- HOL `sExp_size`. -/
def displayExprSize : DisplayExpr → Nat
  | .item tra name children =>
      1 + (optionSizeHOL displayTraceSize tra + (name.utf8ByteSize +
        displayExprListSize children))
  | .string value => 1 + value.utf8ByteSize
  | .tuple children => 1 + displayExprListSize children
  | .list children => 1 + displayExprListSize children
def displayExprListSize : List DisplayExpr → Nat
  | [] => 0
  | child :: rest => 1 + (displayExprSize child + displayExprListSize rest)
end

/-- Exact port of HOL `MEM_sExp_size`: a member of an `sExp` list is strictly
    smaller than the list. HOL's two-line induction collapses under `fs`/`rw`;
    the Lean proof is about 4x that length because the constructor cases are
    explicit here, which is the documented Q27 relaxation. -/
@[hol "cakeml/compiler/backend/displayLangScript.sml" "MEM_sExp_size"]
theorem memSExpSize (es : List DisplayExpr) (a : DisplayExpr) (h : a ∈ es) :
    displayExprSize a < displayExprListSize es := by
  induction es with
  | nil => simp at h
  | cons b bs ih =>
      simp only [displayExprListSize]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := ih hmem
        omega

/-- Every `String` payload in a display tree is byte-rangeable.  This is the
tree-level counterpart of `NameRanged` (`Flapjack/Pancake/PanLang/Prog.lean:25`),
used when a HOL `sExp` -- whose `String`/`Item` payloads are `mlstring` -- is
rendered with Lean `String`.  Untagged infrastructure: it records the
byte-rangeability obligation for a display result, not a cross-language
correspondence. -/
def DisplayExprRanged : DisplayExpr → Prop
  | .item _ name children =>
      Flapjack.Pancake.PanLang.NameRanged name ∧ ∀ child ∈ children, DisplayExprRanged child
  | .string value => Flapjack.Pancake.PanLang.NameRanged value
  | .tuple children => ∀ child ∈ children, DisplayExprRanged child
  | .list children => ∀ child ∈ children, DisplayExprRanged child

/-! The small string-tree and pretty intermediate languages used by Cake's
    `display_to_str_tree`/`str_tree_to_strs` boundary. -/

inductive DisplayStrTree where
  | str (value : String)
  | trees (children : List DisplayStrTree)
  | grabLine (tree : DisplayStrTree)

inductive DisplayPretty where
  | parenthesis (body : DisplayPretty)
  | string (value : String)
  | append (left : DisplayPretty) (lineBreak : Bool) (right : DisplayPretty)
  | size (width : Nat) (body : DisplayPretty)

def displayToStrTree : DisplayExpr → DisplayStrTree
  | .item _ name children =>
      .trees (.str name :: children.map displayToStrTree)
  | .string value => .str value
  | .tuple [] => .str "()"
  | .tuple children => .trees (children.map displayToStrTree)
  | .list [] => .str "()"
  | .list children => .trees ((children.map displayToStrTree).map .grabLine)

/-- Every `String` payload of a string tree is byte-rangeable.  This is the
tree-level obligation behind the `str_tree_as_strings` qualifier: it records
that every fragment handed to the rendered `str_tree_to_strs` is byte-rangeable.
Untagged infrastructure, not a cross-language correspondence. -/
def DisplayStrTreeRanged : DisplayStrTree → Prop
  | .str value => Flapjack.Pancake.PanLang.NameRanged value
  | .trees children => ∀ child ∈ children, DisplayStrTreeRanged child
  | .grabLine tree => DisplayStrTreeRanged tree

/-- `displayToStrTree` preserves byte-rangeability. -/
theorem displayToStrTree_ranged {e : DisplayExpr} (h : DisplayExprRanged e) :
    DisplayStrTreeRanged (displayToStrTree e) := by
  have aux := DisplayExpr.rec
    (motive_1 := fun e => DisplayExprRanged e → DisplayStrTreeRanged (displayToStrTree e))
    (motive_2 := fun es => (∀ c ∈ es, DisplayExprRanged c) →
      ∀ c ∈ es.map displayToStrTree, DisplayStrTreeRanged c)
    ?_ ?_ ?_ ?_ ?_ ?_ e
  exact aux h
  · intro trace name children ih h
    simp only [DisplayExprRanged] at h
    simp only [displayToStrTree, DisplayStrTreeRanged]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayStrTreeRanged]
      exact h.1
    · exact ih h.2 c hc
  · intro value h
    simp only [DisplayExprRanged] at h
    simp only [displayToStrTree, DisplayStrTreeRanged]
    exact h
  · intro children ih h
    cases children with
    | nil =>
        simp only [displayToStrTree, DisplayStrTreeRanged]
        simp [Pancake.PanLang.NameRanged]
    | cons c cs =>
        simp only [DisplayExprRanged] at h
        simp only [displayToStrTree, DisplayStrTreeRanged]
        exact ih h
  · intro children ih h
    cases children with
    | nil =>
        simp only [displayToStrTree, DisplayStrTreeRanged]
        simp [Pancake.PanLang.NameRanged]
    | cons c cs =>
        simp only [DisplayExprRanged] at h
        simp only [displayToStrTree, DisplayStrTreeRanged]
        intro x hx
        rw [List.mem_map] at hx
        obtain ⟨t, ht, rfl⟩ := hx
        simp only [DisplayStrTreeRanged]
        exact ih h t ht
  · intro h c hc
    simp at hc
  · intro head tail ih_head ih_tail h
    simp only [List.map_cons]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ih_head (h head (by simp))
    · exact ih_tail (fun x hx => h x (by simp [hx])) c hc

def displayNewlines : List DisplayPretty → DisplayPretty
  | [] => .string ""
  | [pretty] => pretty
  | pretty :: pretties => .append pretty true (displayNewlines pretties)

def displayV2Pretty : DisplayStrTree → DisplayPretty
  | .str value => .string value
  | .grabLine tree => .size 100000 (displayV2Pretty tree)
  | .trees children => .parenthesis (displayNewlines (children.map displayV2Pretty))

def displayGetSize : DisplayPretty → Nat
  | .size width _ => width
  | .append left _ right => displayGetSize left + displayGetSize right + 1
  | .parenthesis body => displayGetSize body + 2
  | .string _ => 0

def displayGetNextSize : DisplayPretty → Nat
  | .size width _ => width
  | .append left _ _ => displayGetNextSize left
  | .parenthesis body => displayGetNextSize body + 2
  | .string _ => 0

def displayAnnotate : DisplayPretty → DisplayPretty
  | .string value => .size value.length (.string value)
  | .parenthesis body =>
      let annotated := displayAnnotate body
      .size (displayGetSize annotated + 2) (.parenthesis annotated)
  | .append left lineBreak right =>
      .append (displayAnnotate left) lineBreak (displayAnnotate right)
  | .size width body => .size width (displayAnnotate body)

def displayRemoveAll : DisplayPretty → DisplayPretty
  | .parenthesis body => .parenthesis (displayRemoveAll body)
  | .string value => .string value
  | .append left _ right =>
      .append (displayRemoveAll left) false (displayRemoveAll right)
  | .size _ body => displayRemoveAll body

def displaySmartRemove : Nat → Nat → DisplayPretty → DisplayPretty
  | _, _, .string value => .string value
  | indent, column, .size width body =>
      if column + width < 70 then
        displayRemoveAll body
      else
        displaySmartRemove indent column body
  | indent, column, .parenthesis body =>
      .parenthesis (displaySmartRemove (indent + 1) (column + 1) body)
  | indent, column, .append left _lineBreak right =>
      let leftSize := displayGetSize left
      let rightSize := displayGetNextSize right
      if column + leftSize + rightSize < 50 then
        .append (displaySmartRemove indent column left) false
          (displaySmartRemove indent (column + leftSize) right)
      else
        .append (displaySmartRemove indent column left) true
          (displaySmartRemove indent indent right)
termination_by _ _ pretty => sizeOf pretty

def displayPrettyDepth : DisplayPretty → Nat
  | .string _ => 1
  | .size _ body | .parenthesis body => 1 + displayPrettyDepth body
  | .append left _ right =>
      1 + max (displayPrettyDepth left) (displayPrettyDepth right)

def displayFlattenFuel : Nat → String → DisplayPretty → List String → List String
  | 0, _, _, rest => rest
  | fuel + 1, indent, .size _ body, rest => displayFlattenFuel fuel indent body rest
  | fuel + 1, indent, .parenthesis body, rest =>
      "(" :: displayFlattenFuel fuel (indent ++ "   ") body (")" :: rest)
  | _fuel + 1, _indent, .string value, rest => value :: rest
  | fuel + 1, indent, .append left lineBreak right, rest =>
      let rightStrings := displayFlattenFuel fuel indent right rest
      displayFlattenFuel fuel indent left
        ((if lineBreak then indent else " ") :: rightStrings)

def displayFlatten (indent : String) (pretty : DisplayPretty)
    (rest : List String) : List String :=
  displayFlattenFuel (displayPrettyDepth pretty + 1) indent pretty rest

def displayStrTreeToStrings (ending : String) (tree : DisplayStrTree) : List String :=
  displayFlatten "\n"
    (displaySmartRemove 0 0
      (displayAnnotate (displayV2Pretty tree))) [ending]

def mapAppendDisplayStrings (render : α → List String) : List α → List String
  | [] => []
  | value :: values => render value ++ mapAppendDisplayStrings render values

/-- HOL `map_to_append_def` (`presLangScript.sml:1476`): build the `app_list`
    concatenation tree over the rendered elements, `Nil` for the empty list and
    `Append (List (f x)) (map_to_append f xs)` for a cons. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "map_to_append_def" 1476]
def mapToAppend {α β : Type} (render : α → List β) : List α → AppList β
  | [] => .nil
  | value :: values => .append (.list (render value)) (mapToAppend render values)

def emptyDisplayItem (name : String) : DisplayExpr :=
  .string name

def opSizeToDisplay : OpSize → DisplayExpr
  | .op8 => emptyDisplayItem "byte"
  | .op16 => emptyDisplayItem "word16"
  | .opW => emptyDisplayItem "word"
  | .op32 => emptyDisplayItem "word32"

def insertDisplayExpressions (value : DisplayExpr)
    (children : List DisplayExpr) : DisplayExpr :=
  match value with
  | .string name => .item none name children
  | expression => expression

def varKindToDisplayString : VarKind → String
  := varKindToString

/-! Cake's `word_to_display_def` prints words as an unpadded, upper-case
    hexadecimal number with a `0x` prefix.  Pancake source words are target
    words, so keep the natural-number projection explicit instead of using a
    potentially different `ToString` instance. -/
class CakeDisplayWord (α : Type u) where
  toNat : α → Nat

instance : CakeDisplayWord Nat where
  toNat := id

instance (width : Nat) : CakeDisplayWord (BitVec width) where
  toNat := BitVec.toNat

/-- The hexadecimal `mlstring` rendering decoded to `String` is byte-rangeable:
    every payload byte is a `BitVec 8` and `Char.ofNat` preserves its code. -/
theorem nameRanged_toStringOfBytes_numToHexMlstring (n : Nat) :
    Flapjack.Pancake.PanLang.NameRanged (toStringOfBytes (numToHexMlstring n)) := by
  unfold Flapjack.Pancake.PanLang.NameRanged toStringOfBytes numToHexMlstring
  simp only [String.toList_ofList, MlString.explode_implode, List.mem_map]
  rintro c ⟨b, -, rfl⟩
  rw [ofNat_toNat_char]
  have := b.isLt
  omega

/-- Original `word_to_display_def` (`presLangScript.sml:77`): the word's
    natural number rendered as the `0x`-prefixed hexadecimal `mlstring`,
    decoded to the display tree's `String` payload.  HOL `w2n` is the reviewed
    `CakeDisplayWord` projection of HOL `'a word`, and the `mlstring` payload has
    no named binder (`names_as_string` empty form) and
    `holMlStringWitness_wordToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_to_display_def" 77
  (names_as_string := []) (cake_display_word := [α])]
def wordToDisplay [CakeDisplayWord α] (value : α) : DisplayExpr :=
  emptyDisplayItem
    (toStringOfBytes (numToHexMlstring (CakeDisplayWord.toNat value)))

/-- Byte-range witness for `wordToDisplay`: the hexadecimal `mlstring` payload
    decodes to byte-rangeable ASCII digits. -/
theorem holMlStringWitness_wordToDisplay {α : Type u_1} [CakeDisplayWord α]
    (value : α) : DisplayExprRanged (wordToDisplay value) := by
  simp only [wordToDisplay, emptyDisplayItem, DisplayExprRanged]
  exact nameRanged_toStringOfBytes_numToHexMlstring _

/-- The reviewed `CakeDisplayWord` instance used by `wordToDisplay` is the
    canonical `BitVec` projection at a positive width. -/
theorem holCakeDisplayWordWitness_wordToDisplay {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl

/-- Original `item_with_word_def` (`presLangScript.sml:81`): a named item whose
    only child is the CakeML hexadecimal rendering of the word.  The `name`
    binder is byte-observable and `α` carries the reviewed `CakeDisplayWord`
    rendering. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "item_with_word_def" 81
  (names_as_string := [name]) (names_as_string_boundary := [name])
  (cake_display_word := [α])]
def itemWithWord [CakeDisplayWord α] (name : String) (value : α) : DisplayExpr :=
  .item none name [wordToDisplay value]

/-- Byte-range witness for `itemWithWord`: the item name is byte-rangeable by
    hypothesis and the only child is the byte-rangeable word rendering. -/
theorem holMlStringWitness_itemWithWord {α : Type u_1} [CakeDisplayWord α]
    (name : String) (value : α) (hname : Flapjack.Pancake.PanLang.NameRanged name) :
    DisplayExprRanged (itemWithWord name value) := by
  simp only [itemWithWord, DisplayExprRanged]
  refine ⟨hname, ?_⟩
  intro child hc
  rw [List.mem_singleton] at hc
  rw [hc]
  exact holMlStringWitness_wordToDisplay value

/-- The reviewed `CakeDisplayWord` instance used by `itemWithWord` is the
    canonical `BitVec` projection at a positive width. -/
theorem holCakeDisplayWordWitness_itemWithWord {width : Nat} [NeZero width]
    (v : BitVec width) : CakeDisplayWord.toNat v = BitVec.toNat v := rfl


/-! The typed output-boundary counterpart of Cake's `any_pan_prog_pp_def`
    (`pan_passesScript.sml:660-666`).  Backend Cake stages are represented by
    their already-rendered string stream because the source/backend ASTs are
    not part of Flapjack's source-shaped language. -/

def destAnnot (program : Prog α) : Option (String × String) :=
  match program with
  | .annot tag text => some (tag, text)
  | _ => none

end Flapjack
