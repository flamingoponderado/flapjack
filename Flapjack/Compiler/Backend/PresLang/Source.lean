module

public import Flapjack.AstHOL.Syntax
public import Flapjack.Display
public import Flapjack.Pancake.PanLang.NameRangedToString

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! CakeML source-language presentation for the compiler explorer, following
`cakeml/compiler/backend/presLangScript.sml`'s `id_to_display_def`,
`lit_to_display_def`, `ast_t_to_display_def`, `pat_to_display_def`,
`op_to_display_def`, `exp_to_display_def`, `source_to_display_dec_def`, and
`source_to_strs_def`.

The existing display tree uses Lean strings. `byteString` maps each HOL byte
to the Unicode scalar with the same value, and `declarationBytes` writes those
scalars as individual bytes rather than encoding them as UTF-8.
These definitions are not tagged as HOL ports: their result uses the existing
String-backed `DisplayExpr`/`DisplayStrTree` rather than HOL's `mlstring`
carriers, and the byte encoding has not been proved to preserve those carriers.
The explorer does not yet execute this source-stage printer. -/
namespace Flapjack.Compiler.Backend.PresLang.Source

open Flapjack.AstHOL Flapjack.NamespaceHOL Flapjack.Basis.Pure.MlString
open Flapjack.Pancake.PanLang

local instance (s : String) : Decidable (NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

/-- Embed each HOL character as the scalar with the same byte value. -/
def byteString (s : MlString) : String :=
  String.ofList (s.explode.map (fun b => Char.ofNat b.toNat))

/-- A value below 256 printed through `Char.ofNat` keeps its value, so every
    character `byteString` builds is the scalar with the input byte's value. -/
theorem char_ofNat_toNat_of_lt_256 (n : Nat) (h : n < 256) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by
    simp [Nat.isValidChar]
    omega
  rw [Char.ofNat]
  simp only [dite_eq_left hv]
  show (BitVec.ofNatLT n _).toNat = n
  exact BitVec.toNat_ofNatLT n _

/-- `byteString` produces a byte-rangeable `String`. -/
theorem nameRanged_byteString (s : MlString) :
    Flapjack.Pancake.PanLang.NameRanged (byteString s) := by
  unfold byteString Flapjack.Pancake.PanLang.NameRanged
  rw [String.toList_ofList]
  intro c hc
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc
  rw [char_ofNat_toNat_of_lt_256 b.toNat b.isLt]
  exact b.isLt

private def text (s : MlString) : DisplayExpr := .string (byteString s)

/-- HOL `num_to_varn_aux_def` (`presLangScript.sml:537`): the base-26 variable
    name for a number, as a character list. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_varn_aux_def" 537]
def numToVarnAux (n : Nat) : List HolChar :=
  if n < 26 then [BitVec.ofNat 8 (97 + n)]
  else numToVarnAux ((n / 26) - 1) ++ [BitVec.ofNat 8 (97 + (n % 26))]
termination_by n
decreasing_by omega

/-- HOL `num_to_varn_def` (`presLangScript.sml:545`): the variable name for a
    number. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_varn_def" 545]
def numToVarn (n : Nat) : MlString := MlString.implode (numToVarnAux n)

/-- HOL `display_num_as_varn_def` (`presLangScript.sml:549`): a number shown as
    its variable name. The only carrier difference is HOL's `mlstring` payload
    rendered as Lean `String`; no named binder carries it, so the qualifier uses
    empty lists and `holMlStringWitness_displayNumAsVarn` proves the bytes are
    preserved. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "display_num_as_varn_def" 549
  (names_as_string := []) (names_as_string_boundary := [])]
def displayNumAsVarn (n : Nat) : DisplayExpr := text (numToVarn n)

/-- Byte-range witness for `displayNumAsVarn`: every byte of the variable name
    is embedded as the scalar with the same value. -/
theorem holMlStringWitness_displayNumAsVarn (n : Nat) :
    DisplayExprRanged (displayNumAsVarn n) := by
  simp only [displayNumAsVarn, text, DisplayExprRanged]
  exact nameRanged_byteString (numToVarn n)

/-- HOL `num_to_varn_list_def` (`presLangScript.sml:553`): the list of variable
    names `h + n`, `h + n - 1`, …, `h + 1`. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_varn_list_def" 553]
def numToVarnList (h n : Nat) : List MlString :=
  if n = 0 then [] else numToVarn (h + n) :: numToVarnList h (n - 1)
termination_by n
decreasing_by omega
private def item (name : String) (children : List DisplayExpr) : DisplayExpr :=
  .item none name children
private def opt (f : α → DisplayExpr) : Option α → DisplayExpr
  | none => .string "none"
  | some x => item "some" [f x]

/-- Display source identifiers, preserving each byte of module and name. -/
def ident : Ident MlString MlString → DisplayExpr
  | .short n => item "Short" [text n]
  | .long n i => item "Long" [text n, ident i]

/-- HOL `id_to_display_def` (`presLangScript.sml:289`): the identifier as a
    named item, `Long` nesting its qualifier. The `mlstring` names become the
    payload, so `n` is byte-observable; the item names are literals. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "id_to_display_def" 289
  (names_as_string := [n]) (names_as_string_boundary := [n])]
def idToDisplay : Ident MlString MlString → DisplayExpr := ident

/-- Byte-range witness for `idToDisplay`: every `Short`/`Long` payload is a
    byte-string rendered from an `MlString`, which is always byte-rangeable. -/
theorem holMlStringWitness_idToDisplay (i : Ident MlString MlString) :
    DisplayExprRanged (idToDisplay i) := by
  induction i with
  | short n =>
    simp only [idToDisplay, ident, item, text, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    simp only [DisplayExprRanged]
    exact nameRanged_byteString n
  | long n i ih =>
    simp only [idToDisplay, ident, item, text, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      exact nameRanged_byteString n
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact ih

def integerText (i : Int) : String :=
  if i < 0 then "~" ++ toString i.natAbs else toString i

/-- Display a source literal, including CakeML's unescaped character form. -/
def literal : Lit → DisplayExpr
  | .intLit n => item "IntLit" [.string (integerText n)]
  | .char c => item "Char" [.string ("#\"" ++ String.singleton (Char.ofNat c.toNat) ++ "\"")]
  | .strLit s => item "StrLit" [text s]
  | .word8 w => item "Word8" [wordToDisplay w]
  | .word64 w => item "Word64" [wordToDisplay w]
  | .float64 w => item "Float64" [wordToDisplay w]

/-- HOL `lit_to_display_def` (`presLangScript.sml:85`): the literal as a named
    item, words rendered by `word_to_display`.  The payloads are HOL `mlstring`s
    rendered as Lean `String`s with no named binder, so the qualifier uses empty
    lists; `holMlStringWitness_litToDisplay` proves the tree byte-rangeable.
    Fixed-width `word8`/`word64`/`float64` keep the concrete `BitVec` instances
    of `wordToDisplay`. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "lit_to_display_def" 85
  (names_as_string := []) (names_as_string_boundary := [])]
def litToDisplay : Lit → DisplayExpr := literal

/-- Display a source type annotation. CakeML labels the `Atapp` case
`Attup`; this seemingly surprising spelling is intentional. -/
def astType : AstT → DisplayExpr
  | .atvar n => item "Atvar" [text n]
  | .atfun a b => item "Atfun" [astType a, astType b]
  | .attup ts => item "Attup" [.tuple (ts.map astType)]
  | .atapp ts id => item "Attup" [.tuple (ts.map astType), ident id]

/-- HOL `ast_t_to_display_def` (`presLangScript.sml:296`): the source type
    annotation. The `Atvar` payload and the identifier's names are `mlstring`s in
    HOL and Lean `String`s here, so the qualifier uses empty lists;
    `holMlStringWitness_astTToDisplay` proves the tree byte-rangeable. The HOL
    definition's mutual `ast_t_to_display_list` clause is the `List.map` here. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "ast_t_to_display_def" 296
  (names_as_string := []) (names_as_string_boundary := [])]
def astTToDisplay : AstT → DisplayExpr := astType

/-- Byte-range witness for `astTToDisplay`: every payload is either a byte-string
rendered from an `MlString` or an identifier already covered by
`holMlStringWitness_idToDisplay`. -/
theorem holMlStringWitness_astTToDisplay (t : AstT) :
    DisplayExprRanged (astTToDisplay t) :=
  AstT.rec (motive_1 := fun t => DisplayExprRanged (astTToDisplay t))
    (motive_2 := fun ts => ∀ x ∈ ts, DisplayExprRanged (astTToDisplay x))
    (fun n => by
      simp only [astTToDisplay, astType, item, text, DisplayExprRanged]
      exact ⟨by decide, fun child hc => by
        rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        exact nameRanged_byteString n⟩)
    (fun a b iha ihb => by
      simp only [astTToDisplay, astType, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact iha
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihb)
    (fun ts ih => by
      simp only [astTToDisplay, astType, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      simp only [DisplayExprRanged]
      intro c hc'
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
      exact ih x hx)
    (fun ts id ih => by
      simp only [astTToDisplay, astType, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [DisplayExprRanged]
        intro c hc'
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hc'
        exact ih x hx
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_idToDisplay id)
    (fun x hx => by simp at hx)
    (fun head tail ih ihs => by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ih
      · exact ihs x hx)
    t

/-- Display a source pattern and its nested constructor arguments. -/
def pattern : Pat → DisplayExpr
  | .pany => item "Pany" []
  | .pvar n => item "Pvar" [text n]
  | .plit l => item "Plit" [literal l]
  | .pcon id ps => item "Pcon" [opt ident id, .tuple (ps.map pattern)]
  | .pas p n => item "Pas" [pattern p, text n]
  | .pref p => item "Pref" [pattern p]
  | .ptannot p t => item "Ptannot" [pattern p, astType t]

/-- HOL `pat_to_display_def` (`presLangScript.sml:311`): the source pattern.
    Identifier payloads are `mlstring`s rendered as Lean `String`s with no
    named binder (empty-list qualifier); `holMlStringWitness_patToDisplay`
    proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "pat_to_display_def" 311
  (names_as_string := []) (names_as_string_boundary := [])]
def patToDisplay : Pat → DisplayExpr := pattern

def wordSize : WordSize → DisplayExpr
  | .w8 => .string "W8" | .w64 => .string "W64"

/-- HOL `word_size_to_display_def` (`presLangScript.sml:143`): the word size
    as a named item. The two payloads are `mlstring` literals in HOL and Lean
    `String`s here, with no named binder, so the qualifier uses empty lists;
    `holMlStringWitness_wordSizeToDisplay` proves them byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "word_size_to_display_def" 143
  (names_as_string := []) (names_as_string_boundary := [])]
def wordSizeToDisplay : WordSize → DisplayExpr := wordSize

/-- Byte-range witness for `wordSizeToDisplay`: the two ASCII labels. -/
theorem holMlStringWitness_wordSizeToDisplay (x : WordSize) :
    DisplayExprRanged (wordSizeToDisplay x) := by
  cases x
  · show DisplayExprRanged (wordSizeToDisplay .w8)
    simp only [wordSizeToDisplay, wordSize, DisplayExprRanged]
    decide
  · show DisplayExprRanged (wordSizeToDisplay .w64)
    simp only [wordSizeToDisplay, wordSize, DisplayExprRanged]
    decide

/-- HOL `prim_type_to_display_def` (`presLangScript.sml:217`): the primitive
    type as a named item, with anonymous `mlstring` labels (empty-list
    qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "prim_type_to_display_def" 217
  (names_as_string := []) (names_as_string_boundary := [])]
def primTypeToDisplay : PrimType → DisplayExpr
  | .boolT => .string "BoolT" | .intT => .string "IntT"
  | .charT => .string "CharT" | .strT => .string "StrT"
  | .float64T => .string "Float64T"
  | .wordT .w8 => .string "WordT_W8" | .wordT .w64 => .string "WordT_W64"

/-- Byte-range witness for `primTypeToDisplay`: the seven ASCII labels. -/
theorem holMlStringWitness_primTypeToDisplay (t : PrimType) :
    DisplayExprRanged (primTypeToDisplay t) := by
  cases t with
  | boolT =>
    simp only [primTypeToDisplay, DisplayExprRanged]
    decide
  | intT =>
    simp only [primTypeToDisplay, DisplayExprRanged]
    decide
  | charT =>
    simp only [primTypeToDisplay, DisplayExprRanged]
    decide
  | strT =>
    simp only [primTypeToDisplay, DisplayExprRanged]
    decide
  | float64T =>
    simp only [primTypeToDisplay, DisplayExprRanged]
    decide
  | wordT w =>
    cases w
    all_goals simp only [primTypeToDisplay, DisplayExprRanged]
    all_goals decide

private def primType : PrimType → DisplayExpr := primTypeToDisplay

/-- HOL `arith_to_display_def` (`presLangScript.sml:201`): the arithmetic
    operator as a named item.  The labels are anonymous `mlstring` payloads
    (empty-list qualifier); `holMlStringWitness_arithToDisplay` proves them
    byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "arith_to_display_def" 201
  (names_as_string := []) (names_as_string_boundary := [])]
def arithToDisplay : Arith → DisplayExpr
  | .add => .string "Add" | .sub => .string "Sub" | .mul => .string "Mul"
  | .div => .string "Div" | .mod => .string "Mod" | .neg => .string "Neg"
  | .and => .string "And" | .xor => .string "Xor" | .or => .string "Or"
  | .not => .string "Not" | .abs => .string "Abs" | .sqrt => .string "Sqrt"
  | .fma => .string "FMA"

private def arithmetic : Arith → DisplayExpr := arithToDisplay

def comparison : Opb → DisplayExpr
  | .lt => .string "Lt" | .gt => .string "Gt"
  | .leq => .string "Leq" | .geq => .string "Geq"

def test : Test → DisplayExpr
  | .equal => .string "Equal"
  | .compare c => item "Compare" [comparison c]
  | .altCompare c => item "AltCompare" [comparison c]

/-- HOL `opb_to_display_def` (`presLangScript.sml:149`): the comparison
    operator as a named item, with anonymous `mlstring` labels (empty-list
    qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "opb_to_display_def" 149
  (names_as_string := []) (names_as_string_boundary := [])]
def opbToDisplay : Opb → DisplayExpr := comparison

/-- Byte-range fact for the comparison operator labels (`Lt`/`Gt`/`Leq`/`Geq`). -/
private theorem comparison_ranged (c : Opb) : DisplayExprRanged (comparison c) := by
  cases c
  · show DisplayExprRanged (comparison .lt)
    simp only [comparison, DisplayExprRanged]
    decide
  · show DisplayExprRanged (comparison .gt)
    simp only [comparison, DisplayExprRanged]
    decide
  · show DisplayExprRanged (comparison .leq)
    simp only [comparison, DisplayExprRanged]
    decide
  · show DisplayExprRanged (comparison .geq)
    simp only [comparison, DisplayExprRanged]
    decide

/-- Byte-range witness for `opbToDisplay`: the comparison labels already shown
    byte-rangeable by `comparison_ranged`. -/
theorem holMlStringWitness_opbToDisplay (c : Opb) :
    DisplayExprRanged (opbToDisplay c) := comparison_ranged c

/-- HOL `test_to_display_def` (`presLangScript.sml:195`): the word test as a
    named item, with `Compare`/`AltCompare` carrying the operator child. The
    item names are anonymous `mlstring` literals, so the qualifier uses empty
    lists; `holMlStringWitness_testToDisplay` proves the whole tree. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "test_to_display_def" 195
  (names_as_string := []) (names_as_string_boundary := [])]
def testToDisplay : Test → DisplayExpr := test

/-- Byte-range witness for `testToDisplay`: the item names are ASCII and the
    operator child is a comparison label. -/
theorem holMlStringWitness_testToDisplay (t : Test) :
    DisplayExprRanged (testToDisplay t) := by
  cases t with
  | equal =>
    show DisplayExprRanged (testToDisplay .equal)
    simp only [testToDisplay, test, DisplayExprRanged]
    decide
  | compare c =>
    simp only [testToDisplay, test, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact comparison_ranged c
  | altCompare c =>
    simp only [testToDisplay, test, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact comparison_ranged c

def shift : Shift → DisplayExpr
  | .lsl => .string "Lsl" | .lsr => .string "Lsr"
  | .asr => .string "Asr" | .ror => .string "Ror"

/-- HOL `shift_to_display_def` (`presLangScript.sml:171`): the shift as a
    named item, with anonymous `mlstring` labels (empty-list qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "shift_to_display_def" 171
  (names_as_string := []) (names_as_string_boundary := [])]
def shiftToDisplay : Shift → DisplayExpr := shift

/-- Byte-range witness for `shiftToDisplay`: the four ASCII labels. -/
theorem holMlStringWitness_shiftToDisplay (s : Shift) :
    DisplayExprRanged (shiftToDisplay s) := by
  cases s
  all_goals simp only [shiftToDisplay, shift, DisplayExprRanged]
  all_goals decide

/-- HOL `thunk_mode_to_display_def` (`presLangScript.sml:181`): the thunk
    evaluation mode as a named item. Empty-list qualifier: anonymous `mlstring`
    literals; `holMlStringWitness_thunkModeToDisplay` proves them byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "thunk_mode_to_display_def" 181
  (names_as_string := []) (names_as_string_boundary := [])]
def thunkModeToDisplay : ThunkMode → DisplayExpr
  | .evaluated => .string "Evaluated" | .notEvaluated => .string "NotEvaluated"

/-- Byte-range witness for `thunkModeToDisplay`: the two ASCII labels. -/
theorem holMlStringWitness_thunkModeToDisplay (m : ThunkMode) :
    DisplayExprRanged (thunkModeToDisplay m) := by
  cases m
  · show DisplayExprRanged (thunkModeToDisplay .evaluated)
    simp only [thunkModeToDisplay, DisplayExprRanged]
    decide
  · show DisplayExprRanged (thunkModeToDisplay .notEvaluated)
    simp only [thunkModeToDisplay, DisplayExprRanged]
    decide

private def thunkMode : ThunkMode → DisplayExpr := thunkModeToDisplay

def thunk : ThunkOp → DisplayExpr
  | .allocThunk m => item "AllocThunk" [thunkMode m]
  | .updateThunk m => item "UpdateThunk" [thunkMode m]
  | .forceThunk => .string "ForceThunk"

/-- HOL `thunk_op_to_display_def` (`presLangScript.sml:187`): the thunk
    operation as a named item, with anonymous `mlstring` labels (empty-list
    qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "thunk_op_to_display_def" 187
  (names_as_string := []) (names_as_string_boundary := [])]
def thunkOpToDisplay : ThunkOp → DisplayExpr := thunk

/-- Byte-range witness for `thunkOpToDisplay`: the ASCII item names and the
    byte-rangeable thunk-mode child. -/
theorem holMlStringWitness_thunkOpToDisplay (op : ThunkOp) :
    DisplayExprRanged (thunkOpToDisplay op) := by
  cases op with
  | allocThunk m =>
    show DisplayExprRanged (thunkOpToDisplay (.allocThunk m))
    simp only [thunkOpToDisplay, thunk, thunkMode, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_thunkModeToDisplay m
  | updateThunk m =>
    show DisplayExprRanged (thunkOpToDisplay (.updateThunk m))
    simp only [thunkOpToDisplay, thunk, thunkMode, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_thunkModeToDisplay m
  | forceThunk =>
    show DisplayExprRanged (thunkOpToDisplay .forceThunk)
    simp only [thunkOpToDisplay, thunk, DisplayExprRanged]
    decide

/-- Display source primitives using the original explorer's spellings. -/
def op : Op → DisplayExpr
  | .arith a t => item "Arith" [arithmetic a, primType t]
  | .fromTo a b => item "FromTo" [primType a, primType b]
  | .shift w s n => item "Shift" [wordSize w, shift s, .string (toString n)]
  | .test t ty => item "Test" [test t, primType ty]
  | .equality => .string "Equality" | .opapp => .string "Opapp"
  | .opassign => .string "Opassign" | .opref => .string "Opref"
  | .opderef => .string "Opderef" | .aw8alloc => .string "Aw8alloc"
  | .aw8sub => .string "Aw8sub" | .aw8length => .string "Aw8length"
  | .aw8update => .string "Aw8update" | .copyStrStr => .string "CopyStrStr"
  | .copyStrAw8 => .string "CopyStrAw8" | .copyAw8Str => .string "CopyAw8Str"
  | .copyAw8Aw8 => .string "CopyAw8Aw8" | .xorAw8StrUnsafe => .string "XorAw8Str_unsafe"
  | .implode => .string "Implode" | .explode => .string "Explode"
  | .strsub => .string "Strsub" | .strlen => .string "Strlen" | .strcat => .string "Strcat"
  | .vfromList => .string "VfromList" | .vsub => .string "Vsub"
  | .vlength => .string "Vlength" | .aalloc => .string "Aalloc"
  | .aallocEmpty => .string "AallocEmpty" | .aallocFixed => .string "AallocFixed"
  | .asub => .string "Asub" | .alength => .string "Alength" | .aupdate => .string "Aupdate"
  | .vsubUnsafe => .string "Vsub_unsafe" | .asubUnsafe => .string "Asub_unsafe"
  | .aupdateUnsafe => .string "Aupdate_unsafe" | .aw8subUnsafe => .string "Aw8sub_unsafe"
  | .aw8updateUnsafe => .string "Aw8update_unsafe"
  | .thunkOp t => thunk t | .listAppend => .string "ListAppend"
  | .configGC => .string "ConfigGC" | .ffi _ => .string "FFI v35"
  | .eval => .string "Eval" | .envId => .string "Env_id"

/-- HOL `op_to_display_def` (`presLangScript.sml:231`): the source operator.
    Anonymous `mlstring` labels and the decimal shift count are rendered as
    Lean `String`s (empty-list qualifier); `holMlStringWitness_opToDisplay`
    proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "op_to_display_def" 232
  (names_as_string := []) (names_as_string_boundary := [])]
def opToDisplay : Op → DisplayExpr := op

/-- HOL `lop_to_display_def` (`presLangScript.sml:227`): the logical
    operator as a named item, with anonymous `mlstring` labels (empty-list
    qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "lop_to_display_def" 227
  (names_as_string := []) (names_as_string_boundary := [])]
def lopToDisplay : Lop → DisplayExpr
  | .andalso => .string "Andalso" | .orelse => .string "Orelse"

/-- Byte-range witness for `lopToDisplay`: the two ASCII labels. -/
theorem holMlStringWitness_lopToDisplay (op : Lop) :
    DisplayExprRanged (lopToDisplay op) := by
  cases op
  all_goals simp only [lopToDisplay, DisplayExprRanged]
  all_goals decide

private def logical : Lop → DisplayExpr := lopToDisplay

mutual
/-- Display a source expression and its pattern and recursive-function lists. -/
def expression : AstHOL.Exp → DisplayExpr
  | .lit l => item "Lit" [literal l]
  | .raise e => item "Raise" [expression e]
  | .con id es => item "Con" [opt ident id, .tuple (es.map expression)]
  | .var id => item "Var" [ident id]
  | .fn n e => item "Fun" [text n, expression e]
  | .app o es => item "App" (op o :: es.map expression)
  | .log o a b => item "Log" [logical o, expression a, expression b]
  | .if_ a b c => item "If" [expression a, expression b, expression c]
  | .let_ n a b => item "Let" [opt text n, expression a, expression b]
  | .mat e cases => item "Mat" [expression e, .tuple (clauses cases)]
  | .handle e cases => item "Handle" [expression e, .tuple (clauses cases)]
  | .letrec fs e => item "Letrec" [.tuple (functions fs), expression e]
  | .tannot e _ => item "Tannot" [expression e]
  | .lannot e _ => item "Lannot" [expression e]
termination_by e => sizeOf e

private def clauses : List (Pat × AstHOL.Exp) → List DisplayExpr
  | [] => []
  | (p, e) :: rest => .tuple [pattern p, expression e] :: clauses rest
termination_by xs => sizeOf xs

private def functions : List (VarN × VarN × AstHOL.Exp) → List DisplayExpr
  | [] => []
  | (m, n, e) :: rest => .tuple [text m, text n, expression e] :: functions rest
termination_by xs => sizeOf xs
end

/-- HOL `exp_to_display_def` (`presLangScript.sml:331`): the source expression.
    Identifier payloads are `mlstring`s rendered as Lean `String`s with no
    named binder (empty-list qualifier); `holMlStringWitness_expToDisplay`
    proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "exp_to_display_def" 331
  (names_as_string := []) (names_as_string_boundary := [])]
def expToDisplay : AstHOL.Exp → DisplayExpr := expression

/-- Display source declarations, ignoring location annotations as in CakeML. -/
def declaration : Dec → DisplayExpr
  | .dlet _ p e => item "Dlet" [pattern p, expression e]
  | .dletrec _ fs => item "Dletrec" (functions fs)
  | .dtype _ ts => item "Dtype" (ts.map (fun (ns, n, ctors) =>
      .tuple [.tuple (ns.map text), text n,
        .tuple (ctors.map (fun (c, tys) => .tuple [text c, .tuple (tys.map astType)]))]))
  | .dtabbrev _ ns n t => item "Dtabbrev" [.tuple (ns.map text), text n, astType t]
  | .dexn _ n ts => item "Dexn" [text n, .tuple (ts.map astType)]
  | .dmod n ds => item "Dmod" [text n, .tuple (ds.map declaration)]
  | .dlocal xs ys => item "Dlocal" [.tuple (xs.map declaration), .tuple (ys.map declaration)]
  | .denv n => item "Denv" [text n]

/-- HOL `source_to_display_dec_def` (`presLangScript.sml:381`): the source
    declaration, ignoring location annotations.  Identifier payloads are
    `mlstring`s rendered as Lean `String`s with no named binder, so the
    declaration carries the empty-list `names_as_string` qualifier;
    `holMlStringWitness_sourceToDisplayDec` proves the tree byte-rangeable over
    the nested declaration, type-definition and function lists. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "source_to_display_dec_def" 381
  (names_as_string := []) (names_as_string_boundary := [])]
def sourceToDisplayDec : Dec → DisplayExpr := declaration

/-- Source-stage output fragments. Non-ASCII HOL bytes are represented by
characters with the same numeric values. -/
def declarations (ds : List Dec) : List String :=
  mapAppendDisplayStrings (fun d => displayStrTreeToStrings "\n\n" (displayToStrTree (declaration d))) ds

/-- HOL `source_to_strs_def` (`presLangScript.sml:1481`): render the source
    declarations with CakeML's two-newline separator. The separator and every
    payload are rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_sourceToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "source_to_strs_def" 1481
  (str_tree_as_strings)]
def sourceToStrs (ds : List Dec) : List String := declarations ds

/-- Encode the source-stage fragments as CakeML bytes. The display conversion
above introduces only ASCII characters and scalar values obtained from HOL
bytes, so this reverses `byteString` without applying UTF-8 encoding. -/
def declarationBytes (ds : List Dec) : List HolChar :=
  (declarations ds).flatMap fun fragment =>
    fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)


/-! ## Byte-range witnesses for the tagged source printers -/

/-- `integerText` is byte-rangeable: an optional `~` followed by decimal digits. -/
theorem nameRanged_integerText (i : Int) : NameRanged (integerText i) := by
  unfold integerText
  split
  · exact nameRanged_append (by decide) (nameRanged_toString _)
  · exact nameRanged_toString_int i

/-- CakeML's character literal rendering `#"c"` is byte-rangeable: the byte is
    embedded as the scalar with the same value. -/
private theorem nameRanged_charLit (c : BitVec 8) :
    NameRanged ("#\"" ++ String.singleton (Char.ofNat c.toNat) ++ "\"") := by
  refine nameRanged_append (nameRanged_append (by decide) ?_) (by decide)
  unfold NameRanged
  rw [String.singleton_eq_ofList, String.toList_ofList]
  intro d hd
  rw [List.mem_singleton] at hd
  rw [hd, char_ofNat_toNat_of_lt_256 c.toNat c.isLt]
  exact c.isLt

/-- A fixed-width word rendered by `wordToDisplay` is byte-rangeable. -/
theorem displayExprRanged_wordToDisplay {width : Nat} (v : BitVec width) :
    DisplayExprRanged (wordToDisplay v) := by
  simp only [wordToDisplay, emptyDisplayItem, DisplayExprRanged]
  exact nameRanged_toStringOfBytes_numToHexMlstring _

/-- The unfolded `item` obligation for a one-child item. -/
theorem rangedItem₁ {name : String} (h : NameRanged name) {only : DisplayExpr}
    (honly : DisplayExprRanged only) :
    NameRanged name ∧ ∀ child ∈ [only], DisplayExprRanged child := by
  refine ⟨h, ?_⟩
  intro child hc
  rw [List.mem_singleton] at hc
  rw [hc]
  exact honly

/-- The unfolded `item` obligation for two ranged children. -/
theorem rangedItem₂ {name : String} (h : NameRanged name)
    {first second : DisplayExpr} (hfirst : DisplayExprRanged first)
    (hsecond : DisplayExprRanged second) :
    NameRanged name ∧ ∀ child ∈ [first, second], DisplayExprRanged child := by
  refine ⟨h, ?_⟩
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hfirst
  · rw [List.mem_singleton] at hc
    rw [hc]
    exact hsecond

/-- The unfolded `item` obligation for three ranged children. -/
theorem rangedItem₃ {name : String} (h : NameRanged name)
    {first second third : DisplayExpr} (hfirst : DisplayExprRanged first)
    (hsecond : DisplayExprRanged second) (hthird : DisplayExprRanged third) :
    NameRanged name ∧ ∀ child ∈ [first, second, third], DisplayExprRanged child := by
  refine ⟨h, ?_⟩
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hfirst
  · rcases List.mem_cons.mp hc with rfl | hc
    · exact hsecond
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact hthird

/-- The unfolded `item` obligation for an arbitrary child list. -/
theorem rangedItemList {name : String} (h : NameRanged name)
    {children : List DisplayExpr} (hchildren : ∀ child ∈ children, DisplayExprRanged child) :
    NameRanged name ∧ ∀ child ∈ children, DisplayExprRanged child := ⟨h, hchildren⟩

/-- Byte-range witness for `litToDisplay`: integer, character, string and word
    payloads, each byte-rangeable by the cited lemmas. -/
theorem holMlStringWitness_litToDisplay (l : Lit) :
    DisplayExprRanged (litToDisplay l) := by
  cases l with
  | intLit n =>
    simp only [litToDisplay, literal, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    simp only [DisplayExprRanged]
    exact nameRanged_integerText n
  | char c =>
    simp only [litToDisplay, literal, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    simp only [DisplayExprRanged]
    exact nameRanged_charLit c
  | strLit s =>
    simp only [litToDisplay, literal, item, text, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    simp only [DisplayExprRanged]
    exact nameRanged_byteString s
  | word8 w =>
    simp only [litToDisplay, literal, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact displayExprRanged_wordToDisplay w
  | word64 w =>
    simp only [litToDisplay, literal, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact displayExprRanged_wordToDisplay w
  | float64 w =>
    simp only [litToDisplay, literal, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact displayExprRanged_wordToDisplay w

/-- Byte-range witness for `arithToDisplay`: the thirteen ASCII labels. -/
theorem holMlStringWitness_arithToDisplay (a : Arith) :
    DisplayExprRanged (arithToDisplay a) := by
  cases a
  all_goals simp only [arithToDisplay, DisplayExprRanged]
  all_goals decide

/-- The `Arith` branch of `opToDisplay`. -/
private theorem rangedArithItem (a : Arith) (t : PrimType) :
    NameRanged "Arith" ∧ ∀ child ∈ [arithmetic a, primType t], DisplayExprRanged child := by
  refine ⟨by decide, ?_⟩
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [arithmetic]
    exact holMlStringWitness_arithToDisplay a
  · rw [List.mem_singleton] at hc
    rw [hc]
    simp only [primType]
    exact holMlStringWitness_primTypeToDisplay t

/-- The `FromTo` branch of `opToDisplay`. -/
private theorem rangedFromToItem (first second : PrimType) :
    NameRanged "FromTo" ∧ ∀ child ∈ [primType first, primType second], DisplayExprRanged child := by
  refine ⟨by decide, ?_⟩
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [primType]
    exact holMlStringWitness_primTypeToDisplay first
  · rw [List.mem_singleton] at hc
    rw [hc]
    simp only [primType]
    exact holMlStringWitness_primTypeToDisplay second

/-- The `Shift` branch of `opToDisplay`. -/
private theorem rangedShiftItem (w : WordSize) (s : Shift) (n : Nat) :
    NameRanged "Shift" ∧
      ∀ child ∈ [wordSize w, shift s, .string (toString n)], DisplayExprRanged child := by
  refine ⟨by decide, ?_⟩
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [wordSize]
    exact holMlStringWitness_wordSizeToDisplay w
  · rcases List.mem_cons.mp hc with rfl | hc
    · simp only [shift]
      exact holMlStringWitness_shiftToDisplay s
    · rw [List.mem_singleton] at hc
      rw [hc]
      simp only [DisplayExprRanged]
      exact nameRanged_toString n

/-- The `Test` branch of `opToDisplay`. -/
private theorem rangedTestItem (t : Test) (ty : PrimType) :
    NameRanged "Test" ∧ ∀ child ∈ [test t, primType ty], DisplayExprRanged child := by
  refine ⟨by decide, ?_⟩
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [test]
    exact holMlStringWitness_testToDisplay t
  · rw [List.mem_singleton] at hc
    rw [hc]
    simp only [primType]
    exact holMlStringWitness_primTypeToDisplay ty

/-- The `ThunkOp` branch of `opToDisplay`. -/
private theorem rangedThunkItem (t : ThunkOp) : DisplayExprRanged (thunk t) := by
  simp only [thunk]
  exact holMlStringWitness_thunkOpToDisplay t

/-- A `.tuple` is byte-rangeable when every member is. -/
theorem displayExprRanged_tuple {ds : List DisplayExpr}
    (h : ∀ d ∈ ds, DisplayExprRanged d) : DisplayExprRanged (.tuple ds) := by
  simp only [DisplayExprRanged]
  exact h

/-- Every image of a ranged list is ranged. -/
theorem forall_mem_map_display {α : Type} (f : α → DisplayExpr) (xs : List α)
    (h : ∀ x ∈ xs, DisplayExprRanged (f x)) :
    ∀ d ∈ xs.map f, DisplayExprRanged d := by
  intro d hd
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
  exact h x hx

/-- An `option_to_display` rendering is byte-rangeable when its printer is. -/
private theorem displayExprRanged_opt {α : Type} (f : α → DisplayExpr)
    (hf : ∀ x, DisplayExprRanged (f x)) (o : Option α) :
    DisplayExprRanged (opt f o) := by
  cases o with
  | none =>
    simp only [opt, DisplayExprRanged]
    decide
  | some x =>
    simp only [opt, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact hf x

/-- Byte-range witness for `patToDisplay`: every identifier payload is a
    byte-string and every nested pattern is ranged by the induction hypothesis. -/
theorem holMlStringWitness_patToDisplay (p : Pat) :
    DisplayExprRanged (patToDisplay p) := by
  apply Pat.rec (motive_1 := fun p => DisplayExprRanged (patToDisplay p))
    (motive_2 := fun ps => ∀ q ∈ ps, DisplayExprRanged (patToDisplay q))
  case pany =>
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    simp at hc
  case pvar =>
    intro n
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) (by
      simp only [text, DisplayExprRanged]
      exact nameRanged_byteString n)
  case plit =>
    intro l
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) (holMlStringWitness_litToDisplay l)
  case pcon =>
    intro id ps ih
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact displayExprRanged_opt ident (fun i => holMlStringWitness_idToDisplay i) id
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact displayExprRanged_tuple (forall_mem_map_display pattern ps ih)
  case pref =>
    intro p ih
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) ih
  case pas =>
    intro p n ih
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ih
    · rw [List.mem_singleton] at hc
      rw [hc]
      simp only [text, DisplayExprRanged]
      exact nameRanged_byteString n
  case ptannot =>
    intro p t ih
    simp only [patToDisplay, pattern, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ih
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact holMlStringWitness_astTToDisplay t
  case nil =>
    intro q hq
    simp at hq
  case cons =>
    intro head tail hhead htail q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hhead
    · exact htail q hq

/-- Byte-range witness for `opToDisplay`: every label is ASCII, every nested
    child is a byte-rangeable tagged printer, and the shift count is printed in
    decimal. -/
theorem holMlStringWitness_opToDisplay (o : Op) :
    DisplayExprRanged (opToDisplay o) := by
  cases o
  all_goals simp only [opToDisplay, op, item, DisplayExprRanged]
  all_goals first
    | decide
    | exact rangedArithItem _ _
    | exact rangedFromToItem _ _
    | exact rangedShiftItem _ _ _
    | exact rangedTestItem _ _
    | exact rangedThunkItem _

/-- Every clause tuple built by `clauses` is byte-rangeable. -/
private theorem forall_mem_clauses (cs : List (Pat × AstHOL.Exp))
    (h : ∀ c ∈ cs, DisplayExprRanged (.tuple [pattern c.1, expression c.2])) :
    ∀ d ∈ clauses cs, DisplayExprRanged d := by
  induction cs with
  | nil =>
    intro d hd
    simp only [clauses] at hd
    simp at hd
  | cons c rest ih =>
    obtain ⟨p, ex⟩ := c
    intro d hd
    simp only [clauses] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h (p, ex) (by simp)
    · exact ih (fun c' hc' => h c' (by simp [hc'])) d hd

/-- Every function tuple built by `functions` is byte-rangeable. -/
private theorem forall_mem_functions (fs : List (VarN × VarN × AstHOL.Exp))
    (h : ∀ f ∈ fs, DisplayExprRanged (.tuple [text f.1, text f.2.1, expression f.2.2])) :
    ∀ d ∈ functions fs, DisplayExprRanged d := by
  induction fs with
  | nil =>
    intro d hd
    simp only [functions] at hd
    simp at hd
  | cons f rest ih =>
    obtain ⟨m, n, ex⟩ := f
    intro d hd
    simp only [functions] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact h (m, n, ex) (by simp)
    · exact ih (fun f' hf' => h f' (by simp [hf'])) d hd

/-- Byte-range witness for `expToDisplay`: every payload is a byte-string or
    an ASCII label, and every nested pattern, clause and function body is
    ranged by the induction hypotheses. -/
theorem holMlStringWitness_expToDisplay (e : AstHOL.Exp) :
    DisplayExprRanged (expToDisplay e) := by
  refine expression.induct
    (motive1 := fun e => DisplayExprRanged (expToDisplay e))
    (motive2 := fun fs => ∀ d ∈ functions fs, DisplayExprRanged d)
    (motive3 := fun cs => ∀ d ∈ clauses cs, DisplayExprRanged d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro l
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) (holMlStringWitness_litToDisplay l)
  · intro e ih
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) ih
  · intro id es ihs
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact displayExprRanged_opt ident (fun i => holMlStringWitness_idToDisplay i) id
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact displayExprRanged_tuple (forall_mem_map_display expression es ihs)
  · intro id
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) (holMlStringWitness_idToDisplay id)
  · intro n e ih
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [text, DisplayExprRanged]
      exact nameRanged_byteString n
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact ih
  · intro o es ihs
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact holMlStringWitness_opToDisplay o
    · exact forall_mem_map_display expression es ihs child hc
  · intro o a b iha ihb
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [logical]
      exact holMlStringWitness_lopToDisplay o
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact iha
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihb
  · intro a b c iha ihb ihc
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact iha
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ihb
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihc
  · intro n a b iha ihb
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact displayExprRanged_opt text (fun s => by
        simp only [text, DisplayExprRanged]
        exact nameRanged_byteString s) n
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact iha
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihb
  · intro e cases ihE ihCs
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihE
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact displayExprRanged_tuple ihCs
  · intro e cases ihE ihCs
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihE
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact displayExprRanged_tuple ihCs
  · intro fs e ihFs ihE
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact displayExprRanged_tuple ihFs
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact ihE
  · intro e a ih
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) ih
  · intro e a ih
    simp only [expToDisplay, expression, item, DisplayExprRanged]
    exact rangedItem₁ (by decide) ih
  · intro d hd
    simp only [functions] at hd
    simp at hd
  · intro m n e rest ihE ihRest d hd
    simp only [functions] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [DisplayExprRanged]
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · simp only [text, DisplayExprRanged]
        exact nameRanged_byteString m
      · rcases List.mem_cons.mp hc with rfl | hc
        · simp only [text, DisplayExprRanged]
          exact nameRanged_byteString n
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact ihE
    · exact ihRest d hd
  · intro d hd
    simp only [clauses] at hd
    simp at hd
  · intro p e rest ihE ihRest d hd
    simp only [clauses] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [DisplayExprRanged]
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact holMlStringWitness_patToDisplay p
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihE
    · exact ihRest d hd

/-- A single byte-string display is byte-rangeable. -/
private theorem text_ranged (s : MlString) : DisplayExprRanged (text s) := by
  simp only [text, DisplayExprRanged]
  exact nameRanged_byteString s

/-- Byte-range witness for `sourceToDisplayDec`: every identifier payload is a
    byte-string and the nested declaration, type-definition and function lists
    are ranged by the induction hypotheses. -/
theorem holMlStringWitness_sourceToDisplayDec (d : Dec) :
    DisplayExprRanged (sourceToDisplayDec d) := by
  have h : DisplayExprRanged (declaration d) := by
    induction d using declaration.induct with
    | case1 a p e =>
      simp only [declaration, item, DisplayExprRanged]
      exact rangedItem₂ (by decide) (holMlStringWitness_patToDisplay p)
        (holMlStringWitness_expToDisplay e)
    | case2 a fs =>
      simp only [declaration, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      refine forall_mem_functions fs (fun f _ =>
        displayExprRanged_tuple (fun d hd => ?_)) child hc
      rcases List.mem_cons.mp hd with rfl | hd
      · exact text_ranged f.1
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact text_ranged f.2.1
        · rw [List.mem_singleton] at hd
          rw [hd]
          exact holMlStringWitness_expToDisplay f.2.2
    | case3 a ts =>
      simp only [declaration, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      obtain ⟨⟨ns, n, ctors⟩, _, rfl⟩ := List.mem_map.mp hc
      refine displayExprRanged_tuple (fun d hd => ?_)
      rcases List.mem_cons.mp hd with rfl | hd
      · exact displayExprRanged_tuple
          (forall_mem_map_display text ns (fun s _ => text_ranged s))
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact text_ranged n
        · rw [List.mem_singleton] at hd
          rw [hd]
          refine displayExprRanged_tuple (fun e he => ?_)
          obtain ⟨⟨c, tys⟩, _, rfl⟩ := List.mem_map.mp he
          refine displayExprRanged_tuple (fun g hg => ?_)
          rcases List.mem_cons.mp hg with rfl | hg
          · exact text_ranged c
          · rw [List.mem_singleton] at hg
            rw [hg]
            exact displayExprRanged_tuple
              (forall_mem_map_display astType tys
                (fun t _ => holMlStringWitness_astTToDisplay t))
    | case4 a ns n t =>
      simp only [declaration, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact displayExprRanged_tuple
          (forall_mem_map_display text ns (fun s _ => text_ranged s))
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact text_ranged n
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact holMlStringWitness_astTToDisplay t
    | case5 a n ts =>
      simp only [declaration, item, DisplayExprRanged]
      exact rangedItem₂ (by decide) (text_ranged n)
        (displayExprRanged_tuple
          (forall_mem_map_display astType ts
            (fun t _ => holMlStringWitness_astTToDisplay t)))
    | case6 n ds ih =>
      simp only [declaration, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact text_ranged n
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact displayExprRanged_tuple (forall_mem_map_display declaration ds ih)
    | case7 xs ys ihxs ihys =>
      simp only [declaration, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact displayExprRanged_tuple (forall_mem_map_display declaration xs ihxs)
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact displayExprRanged_tuple (forall_mem_map_display declaration ys ihys)
    | case8 n =>
      simp only [declaration, item, DisplayExprRanged]
      exact rangedItem₁ (by decide) (text_ranged n)
  simpa only [sourceToDisplayDec] using h


/-- Byte-range witness for `sourceToStrs`: every rendered declaration tree. -/
theorem holStrTreeWitness_sourceToStrs (ds : List Dec) :
    ∀ d ∈ ds, DisplayStrTreeRanged (displayToStrTree (sourceToDisplayDec d)) := by
  intro d hd
  exact displayToStrTree_ranged (holMlStringWitness_sourceToDisplayDec d)
end Flapjack.Compiler.Backend.PresLang.Source
