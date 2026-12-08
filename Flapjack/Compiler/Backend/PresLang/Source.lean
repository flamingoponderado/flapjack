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

/-- Embed each HOL character as the scalar with the same byte value. -/
def byteString (s : MlString) : String :=
  String.ofList (s.explode.map (fun b => Char.ofNat b.toNat))

/-- A value below 256 printed through `Char.ofNat` keeps its value, so every
    character `byteString` builds is the scalar with the input byte's value. -/
private theorem char_ofNat_toNat_of_lt_256 (n : Nat) (h : n < 256) :
    (Char.ofNat n).toNat = n := by
  have hv : n.isValidChar := by
    simp [Nat.isValidChar]
    omega
  rw [Char.ofNat]
  simp only [dif_pos hv]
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
    item, words rendered by `word_to_display`.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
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
    Untagged for the module's `String`-versus-`mlstring` reason. -/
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
    operator as a named item.  Untagged for the module's `String`-versus-
    `mlstring` reason. -/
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
    Untagged for the module's `String`-versus-`mlstring` reason. -/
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
    declaration, ignoring location annotations.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def sourceToDisplayDec : Dec → DisplayExpr := declaration

/-- Source-stage output fragments. Non-ASCII HOL bytes are represented by
characters with the same numeric values. -/
def declarations (ds : List Dec) : List String :=
  mapAppendDisplayStrings (fun d => displayStrTreeToStrings "\n\n" (displayToStrTree (declaration d))) ds

/-- HOL `source_to_strs_def` (`presLangScript.sml:1481`): render the source
    declarations with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def sourceToStrs (ds : List Dec) : List String := declarations ds

/-- Encode the source-stage fragments as CakeML bytes. The display conversion
above introduces only ASCII characters and scalar values obtained from HOL
bytes, so this reverses `byteString` without applying UTF-8 encoding. -/
def declarationBytes (ds : List Dec) : List HolChar :=
  (declarations ds).flatMap fun fragment =>
    fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

end Flapjack.Compiler.Backend.PresLang.Source
