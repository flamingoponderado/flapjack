module

public import Flapjack.Compiler.Backend.PresLang.Source
public import Flapjack.Compiler.Backend.FlatLang

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! The flat-language explorer printer, following `presLangScript.sml`'s
`opt_con_to_display_def`, `flat_pat_to_display_def`,
`flat_op_to_display_def`, `flat_to_display_def`, and `flat_to_strs_def`.
This code is not tagged as a HOL port: `DisplayExpr` uses Lean strings in
place of HOL `mlstring`, and the byte encoding correspondence remains to be
proved. It is not yet connected to the explorer driver. -/
namespace Flapjack.Compiler.Backend.PresLang.Flat

open Flapjack.Basis.Pure.MlString
open Flapjack.Compiler.Backend

private def text (s : MlString) : DisplayExpr := .string (Source.byteString s)
private def item (name : String) (children : List DisplayExpr) : DisplayExpr :=
  .item none name children
private def number (n : Nat) : DisplayExpr := .string (toString n)

/-- Retain the source trace, including its `None` constructor, in display
items. The plain-text renderer intentionally ignores traces. -/
def trace : BackendCommon.Tra → DisplayTrace
  | .none => .none
  | .sourceLoc a b c d => .sourceLoc a b c d
  | .cons t n => .cons (trace t) n
  | .union a b => .union (trace a) (trace b)

private def traced (t : BackendCommon.Tra) (name : String)
    (children : List DisplayExpr) : DisplayExpr :=
  .item (some (trace t)) name children

/-- Constructor identifiers carry an optional type number. -/
def constructor : Option (Nat × Option Nat) → DisplayExpr
  | none => .string "ConIdNone"
  | some (c, none) => item "ConIdUntyped" [number c]
  | some (c, some t) => item "ConIdTyped" [number c, number t]

private theorem number_ranged (n : Nat) : DisplayExprRanged (number n) := by
  simp only [number, DisplayExprRanged]
  exact Flapjack.Pancake.PanLang.nameRanged_toString n

/-- HOL `opt_con_to_display_def` (`presLangScript.sml:420`): the optional
    constructor identifier as `ConIdNone`/`ConIdUntyped`/`ConIdTyped`. The item
    names are anonymous `mlstring` literals, so the qualifier uses empty lists;
    `holMlStringWitness_optConToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "opt_con_to_display_def" 420
  (names_as_string := []) (names_as_string_boundary := [])]
def optConToDisplay : Option (Nat × Option Nat) → DisplayExpr := constructor

/-- Byte-range witness for `optConToDisplay`: the three item names are ASCII and
    the numeric children are decimal. -/
theorem holMlStringWitness_optConToDisplay (ocon : Option (Nat × Option Nat)) :
    DisplayExprRanged (optConToDisplay ocon) := by
  cases ocon with
  | none =>
    simp only [optConToDisplay, constructor, DisplayExprRanged]
    decide
  | some p =>
    obtain ⟨c, t⟩ := p
    cases t with
    | none =>
      simp only [optConToDisplay, constructor, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rw [List.mem_singleton] at hc
      rw [hc]
      exact number_ranged c
    | some t =>
      simp only [optConToDisplay, constructor, item, DisplayExprRanged]
      refine ⟨by decide, ?_⟩
      intro child hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact number_ranged c
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact number_ranged t

/-- The original pattern printer omits constructor identifiers. -/
def pattern : FlatLang.Pat → DisplayExpr
  | .pvar n => item "Pvar" [text n]
  | .pany => .string "Pany"
  | .plit l => item "Plit" [Source.literal l]
  | .pcon _ ps => item "Pcon" (ps.map pattern)
  | .pas p n => item "Pas" [pattern p, text n]
  | .pref p => item "Pref" [pattern p]

/-- HOL `flat_pat_to_display_def` (`presLangScript.sml:427`): the flat pattern,
    whose `Pcon` case omits the constructor identifier.  Untagged for the
    module's `String`-versus-`mlstring` reason. -/
def flatPatToDisplay : FlatLang.Pat → DisplayExpr := pattern

/-- Display flat-language operators with their numeric operands. -/
def op : FlatLang.Op → DisplayExpr
  | .src o => Source.op o
  | .globalVarAlloc n => item "GlobalVarAlloc" [number n]
  | .globalVarInit n => item "GlobalVarInit" [number n]
  | .globalVarLookup n => item "GlobalVarLookup" [number n]
  | .tagLenEq n m => item "TagLenEq" [number n, number m]
  | .lenEq n => item "LenEq" [number n]
  | .el n => item "El" [number n]
  | .id => .string "Id"

/-- HOL `flat_op_to_display_def` (`presLangScript.sml:445`): the flat operator
    with its numeric operands.  Untagged for the module's `String`-versus-
    `mlstring` reason. -/
def flatOpToDisplay : FlatLang.Op → DisplayExpr := op

private def optionName : Option MlString → DisplayExpr
  | none => .string "none"
  | some n => item "some" [text n]

mutual
/-- Display a flat expression and its nested cases and function bodies. -/
def expression : FlatLang.Exp → DisplayExpr
  | .raise t e => traced t "raise" [expression e]
  | .handle t e cases => traced t "handle" (expression e :: clauses cases)
  | .lit t _ => traced t "lit" []
  | .con t id es => traced t "con" (constructor id :: es.map expression)
  | .varLocal t n => traced t "var_local" [text n]
  | .fn hint n e => traced .none ("fun<" ++ Source.byteString hint ++ ">") [text n, expression e]
  | .app t o es => traced t "app" (op o :: es.map expression)
  | .if_ t a b c => traced t "if" [expression a, expression b, expression c]
  | .mat t e cases => traced t "mat" (expression e :: clauses cases)
  | .let_ t n a b => traced t "let" [optionName n, expression a, expression b]
  | .letrec hint fs e => traced .none ("letrec<" ++ Source.byteString hint ++ ">")
      [.tuple (functions fs), expression e]
termination_by e => sizeOf e

private def clauses : List (FlatLang.Pat × FlatLang.Exp) → List DisplayExpr
  | [] => []
  | (p, e) :: rest => .tuple [pattern p, expression e] :: clauses rest
termination_by xs => sizeOf xs

private def functions : List (MlString × MlString × FlatLang.Exp) → List DisplayExpr
  | [] => []
  | (m, n, e) :: rest => .tuple [text m, text n, expression e] :: functions rest
termination_by xs => sizeOf xs
end

/-- HOL `flat_to_display_def` (`presLangScript.sml:483`): the flat expression.
    Untagged for the module's `String`-versus-`mlstring` reason. -/
def flatToDisplay : FlatLang.Exp → DisplayExpr := expression

/-- Render the flat stage using CakeML's per-expression separators. -/
def expressions (es : List FlatLang.Exp) : List String :=
  mapAppendDisplayStrings (fun e => displayStrTreeToStrings "\n\n" (displayToStrTree (expression e))) es

/-- HOL `flat_to_strs_def` (`presLangScript.sml:1488`): render the flat
    expressions with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def flatToStrs (es : List FlatLang.Exp) : List String := expressions es

/-- Convert byte-valued display characters back to the original output bytes. -/
def expressionBytes (es : List FlatLang.Exp) : List HolChar :=
  (expressions es).flatMap fun fragment =>
    fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

end Flapjack.Compiler.Backend.PresLang.Flat
