module

public import Flapjack.Compiler.Backend.PresLang.Flat
public import Flapjack.Compiler.Backend.ClosLang.Syntax
public import Flapjack.Compiler.Backend.ClosToBvl.Names
public import Flapjack.Misc.Sptree
public import Flapjack.Pancake.PanLang.NameRangedToString

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Closure-language explorer presentation, following the `clos_*_to_display`
definitions in `cakeml/compiler/backend/presLangScript.sml`. It is untagged
because the shared display tree uses String-backed names rather than HOL
`mlstring`, and byte encoding correspondence is not yet proved. The explorer
driver does not yet execute this module. -/
namespace Flapjack.Compiler.Backend.PresLang.Clos

open Flapjack.Basis.Pure.MlString Flapjack.Pancake.PanLang
open Flapjack.Compiler.Backend

local instance (s : String) : Decidable (NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

private def text (s : MlString) : DisplayExpr := .string (Source.byteString s)
private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def integer (n : Int) : DisplayExpr := .string (Source.integerText n)
private def boolean (b : Bool) : DisplayExpr := .string (if b then "True" else "False")
private def optional (f : α → DisplayExpr) : Option α → DisplayExpr
  | none => .string "none"
  | some x => item "some" [f x]
private def traced (t : BackendCommon.Tra) (name : String) (xs : List DisplayExpr) : DisplayExpr :=
  .item (some (Flat.trace t)) name xs

/-- Spreadsheet-style names used for de Bruijn indices: a, ..., z, aa, ... . -/
def varName (n : Nat) : String :=
  let last := String.singleton (Char.ofNat (97 + n % 26))
  if n < 26 then last else varName (n / 26 - 1) ++ last
termination_by n
decreasing_by omega

private def varDisplay (n : Nat) : DisplayExpr := .string (varName n)
private def varNames (base count : Nat) : List DisplayExpr :=
  (List.range count).reverse.map (fun i => varDisplay (base + i + 1))

/-- HOL `attach_name_def` (`presLangScript.sml:559`): the code label for a
    de Bruijn index, `none` when absent and `name@index` when the sparse name
    table has an entry. The payload is HOL's `mlstring` rendered as Lean
    `String`, and no named binder carries it, so the qualifier uses empty lists;
    `holMlStringWitness_attachName` proves the output byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "attach_name_def" 559
  (names_as_string := []) (names_as_string_boundary := [])]
def attachName (names : Spt MlString) : Option Nat → String
  | none => "none"
  | some n => match sptLookup n names with
    | none => toString n
    | some s => Source.byteString s ++ "@" ++ toString n

/-- Byte-range witness for `attachName`: the literal `none`, the decimal index,
    and a name from the sparse table rendered through `byteString`, which is
    always byte-rangeable. -/
theorem holMlStringWitness_attachName (names : Spt MlString) (d : Option Nat) :
    NameRanged (attachName names d) := by
  cases d with
  | none =>
    show NameRanged "none"
    decide
  | some n =>
    show NameRanged (match sptLookup n names with
      | none => toString n
      | some s => Source.byteString s ++ "@" ++ toString n)
    cases hl : sptLookup n names with
    | none =>
      simpa [hl] using nameRanged_toString n
    | some s =>
      simpa [hl] using
        nameRanged_append
          (nameRanged_append (Source.nameRanged_byteString s) (by decide : NameRanged "@"))
          (nameRanged_toString n)

private def constPart : ClosLang.ConstPart → DisplayExpr
  | .int n => item "Int" [integer n]
  | .con n ns => item "Con" [number n, .tuple (ns.map number)]
  | .str s => item "Str" [.string ("\"" ++ Source.byteString s ++ "\"")]
  | .w64 w => item "W64" [wordToDisplay w]

/-- HOL `const_part_to_display_def` (`presLangScript.sml:567`): the constant
    part, with string constants quoted.  Anonymous `mlstring` labels and the
    quoted string payload are rendered as Lean `String`s with no named binder
    (empty-list qualifier); `holMlStringWitness_constPartToDisplay` proves the
    tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "const_part_to_display_def" 567
  (names_as_string := []) (names_as_string_boundary := [])]
def constPartToDisplay : ClosLang.ConstPart → DisplayExpr := constPart

private def constant : ClosLang.Const → DisplayExpr
  | .constInt n => item "ConstInt" [integer n]
  | .constCons n cs => item "ConstCons" [number n, .tuple (cs.map constant)]
  | .constStr s => item "ConstStr" [.string ("\"" ++ Source.byteString s ++ "\"")]
  | .constWord64 w => item "ConstWord64" [wordToDisplay w]

/-- HOL `const_to_display_def` (`presLangScript.sml:578`): the constant, with
    string constants quoted.  Anonymous `mlstring` labels and the quoted string
    payload are rendered as Lean `String`s with no named binder (empty-list
    qualifier); `holMlStringWitness_constToDisplay` proves the tree
    byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "const_to_display_def" 578
  (names_as_string := []) (names_as_string_boundary := [])]
def constToDisplay : ClosLang.Const → DisplayExpr := constant

private def block : ClosLang.BlockOp → DisplayExpr
  | .cons n => item "Cons" [number n] | .elemAt n => item "ElemAt" [number n]
  | .tagLenEq n m => item "TagLenEq" [number n, number m]
  | .boolTest t => item "BoolTest" [Source.test t] | .boolNot => .string "BoolNot"
  | .lenEq n => item "LenEq" [number n] | .tagEq n => item "TagEq" [number n]
  | .lengthBlock => .string "LengthBlock" | .boundsCheckBlock => .string "BoundsCheckBlock"
  | .consExtend n => item "ConsExtend" [number n] | .fromList n => item "FromList" [number n]
  | .listAppend => .string "ListAppend" | .constant c => item "Constant" [constant c]
  | .equal => .string "Equal" | .equalConst c => item "EqualConst" [constPart c]
  | .build cs => item "Build" (cs.map constPart)

private def memory : ClosLang.MemOp → DisplayExpr
  | .ref => .string "Ref" | .update => .string "Update" | .el => .string "El"
  | .length => .string "Length" | .lengthByte => .string "LengthByte"
  | .refByte b => item "RefByte" [boolean b] | .refArray => .string "RefArray"
  | .derefByte => .string "DerefByte" | .updateByte => .string "UpdateByte"
  | .concatByteVec => .string "ConcatByteVec" | .copyByte b => item "CopyByte" [boolean b]
  | .fromListByte => .string "FromListByte" | .toListByte => .string "ToListByte"
  | .lengthByteVec => .string "LengthByteVec" | .derefByteVec => .string "DerefByteVec"
  | .boundsCheckArray => .string "BoundsCheckArray"
  | .boundsCheckByte b => item "BoundsCheckByte" [boolean b]
  | .configGC => .string "ConfigGC" | .stringCmp b c => item "StringCmp" [boolean b, Source.comparison c]
  | .xorByte => .string "XorByte" | .mutCons n m => item "MutCons" [number n, number m]
  | .updateCons => .string "UpdateCons" | .finaliseCons => .string "FinaliseCons"

private def intOp : ClosLang.IntOp → DisplayExpr
  | .const i => item "Const" [integer i] | .add => .string "Add" | .sub => .string "Sub"
  | .mult => .string "Mult" | .div => .string "Div" | .mod => .string "Mod"
  | .less => .string "Less" | .lessEq => .string "LessEq"
  | .greater => .string "Greater" | .greaterEq => .string "GreaterEq"
  | .lessConstSmall n => item "LessConstSmall" [number n]

private def opw : BackendCommon.Opw → DisplayExpr
  | .andw => .string "Andw" | .orw => .string "Orw" | .xor => .string "Xor"
  | .add => .string "Add" | .sub => .string "Sub"

/-- HOL `opw_to_display_def` (`presLangScript.sml:159`): the word operator as
    a named item. Anonymous `mlstring` labels, so the qualifier uses empty
    lists; `holMlStringWitness_opwToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "opw_to_display_def" 159
  (names_as_string := []) (names_as_string_boundary := [])]
def opwToDisplay : BackendCommon.Opw → DisplayExpr := opw

/-- Byte-range witness for `opwToDisplay`: the five ASCII labels. -/
theorem holMlStringWitness_opwToDisplay (op : BackendCommon.Opw) :
    DisplayExprRanged (opwToDisplay op) := by
  cases op
  all_goals simp only [opwToDisplay, opw, DisplayExprRanged]
  all_goals decide

/-- HOL `fp_cmp_to_display_def` (`presLangScript.sml:113`): the FP comparison
    operator as a named item, with anonymous `mlstring` labels (empty-list
    qualifier). -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "fp_cmp_to_display_def" 113
  (names_as_string := []) (names_as_string_boundary := [])]
def fpCmpToDisplay : FpCmp → DisplayExpr
  | .less => .string "FP_Less"
  | .lessEqual => .string "FP_LessEqual"
  | .greater => .string "FP_Greater"
  | .greaterEqual => .string "FP_GreaterEqual"
  | .equal => .string "FP_Equal"

/-- Byte-range witness for `fpCmpToDisplay`: the five ASCII labels. -/
theorem holMlStringWitness_fpCmpToDisplay (c : FpCmp) :
    DisplayExprRanged (fpCmpToDisplay c) := by
  cases c
  all_goals simp only [fpCmpToDisplay, DisplayExprRanged]
  all_goals decide

/-- HOL `fp_uop_to_display_def` (`presLangScript.sml:122`): the FP unary
    operator as a named item, with anonymous `mlstring` labels. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "fp_uop_to_display_def" 122
  (names_as_string := []) (names_as_string_boundary := [])]
def fpUopToDisplay : FpUop → DisplayExpr
  | .abs => .string "FP_Abs"
  | .neg => .string "FP_Neg"
  | .sqrt => .string "FP_Sqrt"

/-- Byte-range witness for `fpUopToDisplay`: the three ASCII labels. -/
theorem holMlStringWitness_fpUopToDisplay (op : FpUop) :
    DisplayExprRanged (fpUopToDisplay op) := by
  cases op
  all_goals simp only [fpUopToDisplay, DisplayExprRanged]
  all_goals decide

/-- HOL `fp_bop_to_display_def` (`presLangScript.sml:129`): the FP binary
    operator as a named item, with anonymous `mlstring` labels. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "fp_bop_to_display_def" 129
  (names_as_string := []) (names_as_string_boundary := [])]
def fpBopToDisplay : FpBop → DisplayExpr
  | .add => .string "FP_Add"
  | .sub => .string "FP_Sub"
  | .mul => .string "FP_Mul"
  | .div => .string "FP_Div"

/-- Byte-range witness for `fpBopToDisplay`: the four ASCII labels. -/
theorem holMlStringWitness_fpBopToDisplay (op : FpBop) :
    DisplayExprRanged (fpBopToDisplay op) := by
  cases op
  all_goals simp only [fpBopToDisplay, DisplayExprRanged]
  all_goals decide

/-- HOL `fp_top_to_display_def` (`presLangScript.sml:137`): the FP top
    operator as a named item. Empty-list qualifier: an anonymous `mlstring`
    literal; `holMlStringWitness_fpTopToDisplay` proves it byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "fp_top_to_display_def" 137
  (names_as_string := []) (names_as_string_boundary := [])]
def fpTopToDisplay : FpTop → DisplayExpr
  | .fma => .string "FP_Fma"

/-- Byte-range witness for `fpTopToDisplay`: the ASCII label. -/
theorem holMlStringWitness_fpTopToDisplay (op : FpTop) :
    DisplayExprRanged (fpTopToDisplay op) := by
  cases op
  simp only [fpTopToDisplay, DisplayExprRanged]
  decide

private def wordOp : ClosLang.WordOp → DisplayExpr
  | .wordOpw w o => item "WordOp" [Source.wordSize w, opw o]
  | .wordShift w s n => item "WordShift" [Source.wordSize w, Source.shift s, number n]
  | .wordTest w t => item "WordTest" [Source.wordSize w, Source.test t]
  | .wordFromInt => .string "WordFromInt" | .wordToInt => .string "WordToInt"
  | .wordFromWord b => item "WordFromWord" [boolean b]
  | .fpCmp c => fpCmpToDisplay c
  | .fpUop o => fpUopToDisplay o
  | .fpBop o => fpBopToDisplay o
  | .fpTop o => fpTopToDisplay o

/-- Display all closure operators, including names for known labels. -/
def op (names : Spt MlString) : ClosLang.Op → DisplayExpr
  | .globOp (.global n) => item "Global" [number n]
  | .globOp (.setGlobal n) => item "SetGlobal" [number n]
  | .globOp .allocGlobal => .string "AllocGlobal" | .globOp .globalsPtr => .string "GlobalsPtr"
  | .globOp .setGlobalsPtr => .string "SetGlobalsPtr" | .blockOp b => block b | .memOp m => memory m
  | .label n => item "Label" [.string (attachName names (some n))]
  | .ffi s => item "FFI" [text s] | .intOp i => intOp i | .wordOp w => wordOp w
  | .install => .string "Install" | .thunkOp t => Source.thunk t

/-- HOL `clos_op_to_display_def` (`presLangScript.sml:594`): the closure
    operator, with labels resolved through the name table.  Anonymous
    `mlstring` labels, the resolved `attach_name` label and the quoted FFI
    string are rendered as Lean `String`s with no named binder (empty-list
    qualifier); `holMlStringWitness_closOpToDisplay` proves the tree
    byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "clos_op_to_display_def" 594
  (names_as_string := []) (names_as_string_boundary := [])]
def closOpToDisplay (names : Spt MlString) (o : ClosLang.Op) : DisplayExpr :=
  op names o

/-- HOL `commas_def` (`presLangScript.sml:682`) over the name-hint list: the
    hints separated by commas. -/
private def commasHints : List String → String
  | [] => ""
  | [x] => x
  | x :: y :: zs => x ++ "," ++ commasHints (y :: zs)

mutual
/-- Render closure expressions with the original de Bruijn naming rules. -/
def expression (names : Spt MlString) (height : Nat) : ClosLang.Exp → DisplayExpr
  | .var t n => traced t "var" [varDisplay (height - n - 1)]
  | .ifThenElse t a b c => traced t "if" [expression names height a, expression names height b, expression names height c]
  | .let _ es e => .list [.string "let", .tuple (bindings names height (es.length - 1) es), expression names (height + es.length) e]
  | .raise t e => traced t "raise" [expression names height e]
  | .tick t e => traced t "tick" [expression names height e]
  | .handle t a b => traced t "handle" [expression names height a, varDisplay height, expression names (height + 1) b]
  | .call t ticks dest es => traced t "call" ([number ticks, .string (attachName names (some dest))] ++ es.map (expression names height))
  | .app t arity e es => traced t "app" ([optional number arity, expression names height e] ++ es.map (expression names height))
  | .fn hint loc free arity e => traced .none ("fn<" ++ Source.byteString hint ++ ">")
      [optional number loc, optional (fun ns => .tuple (ns.map number)) free,
       .tuple (varNames height arity), expression names height e]
  | .letrec hints loc free fs e =>
    traced .none ("letrec<" ++ commasHints (hints.map Source.byteString) ++ ">")
      [optional number loc, optional (fun ns => .tuple (ns.map number)) free,
       .tuple (recursiveBindings names height (fs.length - 1) fs.length fs),
       expression names height e]
  | .op t o es => traced t "op" (op .ln o :: es.map (expression names height))
termination_by e => sizeOf e

private def bindings (names : Spt MlString) (height index : Nat) : List ClosLang.Exp → List DisplayExpr
  | [] => []
  | e :: es => .tuple [varDisplay (height + index), .string "<-", expression names height e] ::
      bindings names height (index - 1) es
termination_by es => sizeOf es

private def recursiveBindings (names : Spt MlString) (height index len : Nat) :
    List (Nat × ClosLang.Exp) → List DisplayExpr
  | [] => []
  | (arity, e) :: es =>
      .tuple [varDisplay (height + index), .tuple (varNames (height + len - 1) arity),
        expression names (height + len + arity) e] :: recursiveBindings names height (index - 1) len es
termination_by es => sizeOf es
end

/-- HOL `clos_to_display_def` (`presLangScript.sml:690`): the closure expression
    at the given height.  Identifier payloads, the resolved labels and the
    `fn<...>`/`letrec<...>` name hints are `mlstring`s rendered as Lean
    `String`s with no named binder (empty-list qualifier);
    `holMlStringWitness_closToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "clos_to_display_def" 690
  (names_as_string := []) (names_as_string_boundary := [])]
def closToDisplay (names : Spt MlString) (height : Nat) (e : ClosLang.Exp) : DisplayExpr :=
  expression names height e

/-- HOL `clos_dec_to_display_def` (`presLangScript.sml:761`): a declaration is
its `dec` tag followed by the expression at height 0.  The ASCII tag is an
anonymous `mlstring` payload (empty-list qualifier);
`holMlStringWitness_closDecToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "clos_dec_to_display_def" 761
  (names_as_string := []) (names_as_string_boundary := [])]
def closDecToDisplay (names : Spt MlString) (dec : ClosLang.Exp) : DisplayExpr :=
  .tuple [.string "dec", expression names 0 dec]

/-- HOL `clos_fun_to_display_def` (`presLangScript.sml:753`): a named function is
its `func` tag, its resolved name, the reversed argument names and the body at the
argument arity.  The ASCII tag, the resolved label and the argument names are
rendered as Lean `String`s with no named binder (empty-list qualifier);
`holMlStringWitness_closFunToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "clos_fun_to_display_def" 753
  (names_as_string := []) (names_as_string_boundary := [])]
def closFunToDisplay (names : Spt MlString) (f : Nat × Nat × ClosLang.Exp) : DisplayExpr :=
  .tuple [.string "func", .string (attachName names (some f.1)),
    .tuple ((List.range f.2.1).reverse.map varDisplay), expression names f.2.1 f.2.2]

private def render (e : DisplayExpr) : List String :=
  displayStrTreeToStrings "\n\n" (displayToStrTree e)

/-- Render closure declarations and named functions in original order. -/
def programs (names : Spt MlString) (decls : List ClosLang.Exp)
    (functions : List (Nat × Nat × ClosLang.Exp)) : List String :=
  mapAppendDisplayStrings (fun e => render (closDecToDisplay names e)) decls ++
  mapAppendDisplayStrings (fun f => render (closFunToDisplay names f)) functions

/-- Convert byte-valued display characters back to the original output bytes. -/
def programBytes (names : Spt MlString) (decls : List ClosLang.Exp)
    (functions : List (Nat × Nat × ClosLang.Exp)) : List HolChar :=
  (programs names decls functions).flatMap fun fragment =>
    fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- Compute the source-name table used by the original `clos_to_strs` and
render the declarations followed by functions. -/
def sourcePrograms (decls : List ClosLang.Exp)
    (functions : List (Nat × Nat × ClosLang.Exp)) : List String :=
  let names := ClosToBvl.getSrcNames (decls ++ functions.map (fun (_, _, body) => body)) .ln
  programs names decls functions

/-- HOL `clos_to_strs_def` (`presLangScript.sml:1495`): compute the source-name
    table, then render declarations followed by functions. The separator and
    every payload are rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_closToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "clos_to_strs_def" 1495
  (str_tree_as_strings)]
def closToStrs (decls : List ClosLang.Exp)
    (functions : List (Nat × Nat × ClosLang.Exp)) : List String :=
  sourcePrograms decls functions

/-! ## Byte-range witnesses for the tagged constant printers -/

/-- Decimal numbers are byte-rangeable. -/
private theorem number_ranged (n : Nat) : DisplayExprRanged (number n) := by
  simp only [number, DisplayExprRanged]
  exact nameRanged_toString n

/-- Signed decimals are byte-rangeable. -/
private theorem integer_ranged (n : Int) : DisplayExprRanged (integer n) := by
  simp only [integer, DisplayExprRanged]
  exact Source.nameRanged_integerText n

/-- A quoted string constant is byte-rangeable. -/
private theorem quoted_ranged (s : MlString) :
    DisplayExprRanged (.string ("\"" ++ Source.byteString s ++ "\"")) := by
  simp only [DisplayExprRanged]
  refine nameRanged_append (nameRanged_append (by decide) (Source.nameRanged_byteString s))
    (by decide)

/-- Byte-range witness for `constPartToDisplay`: the labels are ASCII, the
    integers and constructor tags are decimals, the string payload is a quoted
    byte-string, and the word is the fixed `BitVec 64` rendering. -/
theorem holMlStringWitness_constPartToDisplay (c : ClosLang.ConstPart) :
    DisplayExprRanged (constPartToDisplay c) := by
  cases c with
  | int n =>
    simp only [constPartToDisplay, constPart, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (integer_ranged n)
  | con n ns =>
    simp only [constPartToDisplay, constPart, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged n
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact Source.displayExprRanged_tuple
        (Source.forall_mem_map_display number ns (fun m _ => number_ranged m))
  | str s =>
    simp only [constPartToDisplay, constPart, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (quoted_ranged s)
  | w64 w =>
    simp only [constPartToDisplay, constPart, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (Source.displayExprRanged_wordToDisplay w)

/-- Byte-range witness for `constToDisplay`: the same payloads as the constant
    part, with the nested constant list ranged by the induction hypothesis. -/
theorem holMlStringWitness_constToDisplay (c : ClosLang.Const) :
    DisplayExprRanged (constToDisplay c) := by
  apply ClosLang.Const.rec (motive_1 := fun c => DisplayExprRanged (constToDisplay c))
    (motive_2 := fun cs => ∀ x ∈ cs, DisplayExprRanged (constToDisplay x))
  case constInt =>
    intro n
    simp only [constToDisplay, constant, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (integer_ranged n)
  case constCons =>
    intro n cs ih
    simp only [constToDisplay, constant, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact number_ranged n
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact Source.displayExprRanged_tuple
        (Source.forall_mem_map_display constant cs ih)
  case constStr =>
    intro s
    simp only [constToDisplay, constant, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (quoted_ranged s)
  case constWord64 =>
    intro w
    simp only [constToDisplay, constant, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (Source.displayExprRanged_wordToDisplay w)
  case nil =>
    intro x hx
    simp at hx
  case cons =>
    intro head tail hhead htail x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hhead
    · exact htail x hx

/-! ## Byte-range witness for the tagged closure-operator printer -/

/-- Booleans print as `True`/`False`, both byte-rangeable. -/
private theorem boolean_ranged (b : Bool) : DisplayExprRanged (boolean b) := by
  cases b with
  | true =>
    simp only [boolean, DisplayExprRanged]
    decide
  | false =>
    simp only [boolean, DisplayExprRanged]
    decide

/-- Byte-range witness for the `BlockOp` branch. -/
private theorem block_ranged (b : ClosLang.BlockOp) : DisplayExprRanged (block b) := by
  cases b
  all_goals simp only [block, item, DisplayExprRanged]
  all_goals first
    | decide
    | exact Source.rangedItem₁ (by decide) (number_ranged _)
    | exact Source.rangedItem₂ (by decide) (number_ranged _) (number_ranged _)
    | exact Source.rangedItem₁ (by decide) (Source.holMlStringWitness_testToDisplay _)
    | exact Source.rangedItem₁ (by decide) (holMlStringWitness_constToDisplay _)
    | exact Source.rangedItem₁ (by decide) (holMlStringWitness_constPartToDisplay _)
    | exact Source.rangedItemList (by decide)
        (Source.forall_mem_map_display constPart _
          (fun x _ => holMlStringWitness_constPartToDisplay x))

/-- Byte-range witness for the `MemOp` branch. -/
private theorem memory_ranged (m : ClosLang.MemOp) : DisplayExprRanged (memory m) := by
  cases m
  all_goals simp only [memory, item, DisplayExprRanged]
  all_goals first
    | decide
    | exact Source.rangedItem₁ (by decide) (boolean_ranged _)
    | exact Source.rangedItem₂ (by decide) (boolean_ranged _)
        (Source.holMlStringWitness_opbToDisplay _)
    | exact Source.rangedItem₂ (by decide) (number_ranged _) (number_ranged _)

/-- Byte-range witness for the `IntOp` branch. -/
private theorem intOp_ranged (i : ClosLang.IntOp) : DisplayExprRanged (intOp i) := by
  cases i
  all_goals simp only [intOp, item, DisplayExprRanged]
  all_goals first
    | decide
    | exact Source.rangedItem₁ (by decide) (integer_ranged _)
    | exact Source.rangedItem₁ (by decide) (number_ranged _)

/-- Byte-range witness for the `WordOp` branch. -/
private theorem wordOp_ranged (w : ClosLang.WordOp) : DisplayExprRanged (wordOp w) := by
  cases w
  all_goals simp only [wordOp, item, DisplayExprRanged]
  all_goals first
    | decide
    | exact Source.rangedItem₂ (by decide) (Source.holMlStringWitness_wordSizeToDisplay _)
        (holMlStringWitness_opwToDisplay _)
    | exact Source.rangedItem₃ (by decide) (Source.holMlStringWitness_wordSizeToDisplay _)
        (Source.holMlStringWitness_shiftToDisplay _) (number_ranged _)
    | exact Source.rangedItem₂ (by decide) (Source.holMlStringWitness_wordSizeToDisplay _)
        (Source.holMlStringWitness_testToDisplay _)
    | exact Source.rangedItem₁ (by decide) (boolean_ranged _)
    | exact holMlStringWitness_fpCmpToDisplay _
    | exact holMlStringWitness_fpUopToDisplay _
    | exact holMlStringWitness_fpBopToDisplay _
    | exact holMlStringWitness_fpTopToDisplay _

/-- Byte-range witness for `closOpToDisplay`: every label is ASCII, the
    resolved label and FFI string are byte-strings, and every nested printer is
    a tagged byte-rangeable witness. -/
theorem holMlStringWitness_closOpToDisplay (names : Spt MlString) (o : ClosLang.Op) :
    DisplayExprRanged (closOpToDisplay names o) := by
  cases o with
  | globOp g =>
    cases g
    all_goals simp only [closOpToDisplay, op, item, DisplayExprRanged]
    all_goals first
      | decide
      | exact Source.rangedItem₁ (by decide) (number_ranged _)
  | blockOp b =>
    simp only [closOpToDisplay, op]
    exact block_ranged b
  | memOp m =>
    simp only [closOpToDisplay, op]
    exact memory_ranged m
  | intOp i =>
    simp only [closOpToDisplay, op]
    exact intOp_ranged i
  | wordOp w =>
    simp only [closOpToDisplay, op]
    exact wordOp_ranged w
  | label n =>
    simp only [closOpToDisplay, op, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (by
      simp only [DisplayExprRanged]
      exact holMlStringWitness_attachName names (some n))
  | ffi s =>
    simp only [closOpToDisplay, op, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (by
      simp only [text, DisplayExprRanged]
      exact Source.nameRanged_byteString s)
  | install =>
    simp only [closOpToDisplay, op, DisplayExprRanged]
    decide
  | thunkOp t =>
    simp only [closOpToDisplay, op]
    exact Source.holMlStringWitness_thunkOpToDisplay t

/-- The spreadsheet-style de Bruijn name `a, ..., z, aa, ...` is byte-rangeable. -/
theorem nameRanged_varName (n : Nat) : NameRanged (varName n) := by
  induction n using varName.induct with
  | case1 n hlt =>
    unfold varName
    rw [ite_eq_left hlt]
    unfold NameRanged
    rw [String.singleton_eq_ofList, String.toList_ofList]
    intro c hc
    rw [List.mem_singleton] at hc
    rw [hc]
    have hbound : 97 + n % 26 < 256 := by
      have := Nat.mod_lt n (by decide : 0 < 26)
      omega
    rw [Source.char_ofNat_toNat_of_lt_256 _ hbound]
    omega
  | case2 n hge ih =>
    unfold varName
    rw [ite_eq_right hge]
    unfold NameRanged
    rw [String.toList_append]
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ih c hc
    · rw [String.singleton_eq_ofList, String.toList_ofList] at hc
      rw [List.mem_singleton] at hc
      rw [hc]
      have hbound : 97 + n % 26 < 256 := by
        have := Nat.mod_lt n (by decide : 0 < 26)
        omega
      rw [Source.char_ofNat_toNat_of_lt_256 _ hbound]
      omega

/-- A single de Bruijn name display is byte-rangeable. -/
private theorem varDisplay_ranged (n : Nat) : DisplayExprRanged (varDisplay n) := by
  simp only [varDisplay, DisplayExprRanged]
  exact nameRanged_varName n

/-- The de Bruijn name list is byte-rangeable. -/
private theorem varNames_ranged (base count : Nat) :
    DisplayExprRanged (.tuple (varNames base count)) := by
  simp only [varNames]
  exact Source.displayExprRanged_tuple
    (Source.forall_mem_map_display (fun i => varDisplay (base + i + 1))
      (List.range count).reverse (fun i _ => varDisplay_ranged (base + i + 1)))

/-- An `option_to_display` rendering is byte-rangeable when its printer is. -/
private theorem optional_ranged {α : Type} (f : α → DisplayExpr)
    (hf : ∀ x, DisplayExprRanged (f x)) (o : Option α) :
    DisplayExprRanged (optional f o) := by
  cases o with
  | none =>
    simp only [optional, DisplayExprRanged]
    decide
  | some x =>
    simp only [optional, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    exact hf x

/-- The `fn<...>`/`letrec<...>` name hint is byte-rangeable. -/
private theorem nameHint_ranged (pre hint : String)
    (hpre : NameRanged pre) (hhint : NameRanged hint) :
    NameRanged (pre ++ "<" ++ hint ++ ">") := by
  refine nameRanged_append (nameRanged_append (nameRanged_append hpre (by decide)) hhint)
    (by decide)

/-- Comma-separated name hints are byte-rangeable. -/
private theorem nameRanged_commasHints : ∀ (xs : List String),
    (∀ s ∈ xs, NameRanged s) → NameRanged (commasHints xs)
  | [], _ => by
      simp only [commasHints, NameRanged]
      decide
  | [x], h => by
      simpa [commasHints] using h x (by simp)
  | x :: y :: zs, h => by
      simp only [commasHints]
      exact nameRanged_append (nameRanged_append (h x (by simp)) (by decide))
        (nameRanged_commasHints (y :: zs) (fun s hs => h s (by simp [hs])))

/-- Byte-range witness for `closToDisplay`: every label is ASCII, every name is
    the byte-string de Bruijn spelling, and every nested expression, binding
    list and recursive binding list is ranged by the induction hypotheses. -/
theorem holMlStringWitness_closToDisplay (names : Spt MlString) (height : Nat)
    (e : ClosLang.Exp) : DisplayExprRanged (closToDisplay names height e) := by
  refine expression.induct
    (motive1 := fun height e => DisplayExprRanged (closToDisplay names height e))
    (motive2 := fun height index len fs =>
      ∀ d ∈ recursiveBindings names height index len fs, DisplayExprRanged d)
    (motive3 := fun height index es => ∀ d ∈ bindings names height index es, DisplayExprRanged d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ height e
  · intro height t n
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (varDisplay_ranged _)
  · intro height t a b c iha ihb ihc
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact iha
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ihb
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihc
  · intro height a es e ihs ihE
    simp only [closToDisplay, expression, DisplayExprRanged]
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      decide
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Source.displayExprRanged_tuple ihs
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihE
  · intro height t e ih
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro height t e ih
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro height t a b iha ihb
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact iha
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact varDisplay_ranged _
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihb
  · intro height t ticks dest es ihs
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact number_ranged _
      · rw [List.mem_singleton] at hc
        rw [hc]
        simp only [DisplayExprRanged]
        exact holMlStringWitness_attachName names (some dest)
    · exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height t arity e es ihE ihs
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_append] at hc
    rcases hc with hc | hc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact optional_ranged number (fun n => number_ranged n) arity
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihE
    · exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height hint loc free arity e ih
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨nameHint_ranged "fn" (Source.byteString hint) (by decide)
      (Source.nameRanged_byteString hint), ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact optional_ranged number (fun n => number_ranged n) loc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact optional_ranged (fun ns => .tuple (ns.map number)) (fun ns => by
          simp only [DisplayExprRanged]
          exact Source.forall_mem_map_display number ns (fun m _ => number_ranged m)) free
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact varNames_ranged _ _
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact ih
  · intro height hints loc free fs e ihFs ihE
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨nameHint_ranged "letrec"
      (commasHints (hints.map Source.byteString)) (by decide)
      (nameRanged_commasHints (hints.map Source.byteString) (fun s hs => by
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hs
        exact Source.nameRanged_byteString m)), ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact optional_ranged number (fun n => number_ranged n) loc
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact optional_ranged (fun ns => .tuple (ns.map number)) (fun ns => by
          simp only [DisplayExprRanged]
          exact Source.forall_mem_map_display number ns (fun m _ => number_ranged m)) free
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Source.displayExprRanged_tuple ihFs
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact ihE
  · intro height t o es ihs
    simp only [closToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact holMlStringWitness_closOpToDisplay Spt.ln o
    · exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height index len d hd
    simp only [recursiveBindings] at hd
    simp at hd
  · intro height index len arity e es ihE ihRest d hd
    simp only [recursiveBindings] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [DisplayExprRanged]
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact varDisplay_ranged _
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact varNames_ranged _ _
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact ihE
    · exact ihRest d hd
  · intro height index d hd
    simp only [bindings] at hd
    simp at hd
  · intro height index e es ihE ihRest d hd
    simp only [bindings] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · simp only [DisplayExprRanged]
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact varDisplay_ranged _
      · rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          decide
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact ihE
    · exact ihRest d hd

/-- Byte-range witness for `closFunToDisplay`: the tags are ASCII, the label is
    byte-rangeable by `holMlStringWitness_attachName`, the argument names are
    de Bruijn displays and the body is the tagged `closToDisplay`. -/
theorem holMlStringWitness_closFunToDisplay (names : Spt MlString)
    (f : Nat × Nat × ClosLang.Exp) : DisplayExprRanged (closFunToDisplay names f) := by
  obtain ⟨n, argc, body⟩ := f
  simp only [closFunToDisplay, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    decide
  · rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      exact holMlStringWitness_attachName names (some n)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Source.displayExprRanged_tuple
          (Source.forall_mem_map_display varDisplay (List.range argc).reverse
            (fun i _ => varDisplay_ranged i))
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_closToDisplay names argc body

/-- Byte-range witness for `closDecToDisplay`: the ASCII tag and the tagged
    expression at height 0. -/
theorem holMlStringWitness_closDecToDisplay (names : Spt MlString) (dec : ClosLang.Exp) :
    DisplayExprRanged (closDecToDisplay names dec) := by
  simp only [closDecToDisplay, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    decide
  · rw [List.mem_singleton] at hc
    rw [hc]
    exact holMlStringWitness_closToDisplay names 0 dec


/-- Byte-range witness for `closToStrs`: every declaration and function tree
rendered through the shared layer. -/
theorem holStrTreeWitness_closToStrs (names : Spt MlString) (decls : List ClosLang.Exp)
    (functions : List (Nat × Nat × ClosLang.Exp)) :
    ∀ e ∈ decls.map (closDecToDisplay names) ++ functions.map (closFunToDisplay names),
      DisplayStrTreeRanged (displayToStrTree e) := by
  intro e he
  rw [List.mem_append] at he
  rcases he with he | he
  · rw [List.mem_map] at he
    obtain ⟨d, -, rfl⟩ := he
    exact displayToStrTree_ranged (holMlStringWitness_closDecToDisplay names d)
  · rw [List.mem_map] at he
    obtain ⟨f, -, rfl⟩ := he
    exact displayToStrTree_ranged (holMlStringWitness_closFunToDisplay names f)
end Flapjack.Compiler.Backend.PresLang.Clos
