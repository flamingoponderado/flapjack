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

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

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
    whose `Pcon` case omits the constructor identifier and carries the pattern
    list directly as children.  Identifier payloads are `mlstring`s rendered as
    Lean `String`s with no named binder (empty-list qualifier);
    `holMlStringWitness_flatPatToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "flat_pat_to_display_def" 427
  (names_as_string := []) (names_as_string_boundary := [])]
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
    with its numeric operands.  Anonymous `mlstring` labels and the decimal
    operands are rendered as Lean `String`s with no named binder (empty-list
    qualifier); `holMlStringWitness_flatOpToDisplay` proves the tree
    byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "flat_op_to_display_def" 445
  (names_as_string := []) (names_as_string_boundary := [])]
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

/-- HOL `flat_to_display_def` (`presLangScript.sml:483`): the flat expression,
    retaining the source trace.  Identifier payloads are `mlstring`s rendered as
    Lean `String`s with no named binder (empty-list qualifier);
    `holMlStringWitness_flatToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "flat_to_display_def" 483
  (names_as_string := []) (names_as_string_boundary := [])]
def flatToDisplay : FlatLang.Exp → DisplayExpr := expression

/-- Render the flat stage using CakeML's per-expression separators. -/
def expressions (es : List FlatLang.Exp) : List String :=
  mapAppendDisplayStrings (fun e => displayStrTreeToStrings "\n\n" (displayToStrTree (expression e))) es

/-- HOL `flat_to_strs_def` (`presLangScript.sml:1488`): render the flat
    expressions with CakeML's two-newline separator. The separator and every
    payload are rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_flatToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "flat_to_strs_def" 1488
  (str_tree_as_strings)]
def flatToStrs (es : List FlatLang.Exp) : List String := expressions es

/-- Convert byte-valued display characters back to the original output bytes. -/
def expressionBytes (es : List FlatLang.Exp) : List HolChar :=
  (expressions es).flatMap fun fragment =>
    fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-! ## Byte-range witnesses for the tagged flat printers -/

/-- Byte-range witness for `flatPatToDisplay`: identifier payloads are
    byte-strings, the literal printer is tagged, and nested patterns are ranged
    by the induction hypothesis. -/
theorem holMlStringWitness_flatPatToDisplay (p : FlatLang.Pat) :
    DisplayExprRanged (flatPatToDisplay p) := by
  apply FlatLang.Pat.rec (motive_1 := fun p => DisplayExprRanged (flatPatToDisplay p))
    (motive_2 := fun ps => ∀ q ∈ ps, DisplayExprRanged (flatPatToDisplay q))
  case pany =>
    simp only [flatPatToDisplay, pattern, DisplayExprRanged]
    decide
  case pvar =>
    intro n
    simp only [flatPatToDisplay, pattern, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (by
      simp only [text, DisplayExprRanged]
      exact Source.nameRanged_byteString n)
  case plit =>
    intro l
    simp only [flatPatToDisplay, pattern, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (Source.holMlStringWitness_litToDisplay l)
  case pcon =>
    intro id ps ih
    simp only [flatPatToDisplay, pattern, item, DisplayExprRanged]
    exact Source.rangedItemList (by decide) (Source.forall_mem_map_display pattern ps ih)
  case pas =>
    intro p n ih
    simp only [flatPatToDisplay, pattern, item, DisplayExprRanged]
    exact Source.rangedItem₂ (by decide) ih (by
      simp only [text, DisplayExprRanged]
      exact Source.nameRanged_byteString n)
  case pref =>
    intro p ih
    simp only [flatPatToDisplay, pattern, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  case nil =>
    intro q hq
    simp at hq
  case cons =>
    intro head tail hhead htail q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hhead
    · exact htail q hq

/-- Byte-range witness for `flatOpToDisplay`: the source operator printer is
    tagged and the numeric operands are decimal byte-strings. -/
theorem holMlStringWitness_flatOpToDisplay (o : FlatLang.Op) :
    DisplayExprRanged (flatOpToDisplay o) := by
  cases o
  all_goals simp only [flatOpToDisplay, op, item, DisplayExprRanged]
  all_goals first
    | decide
    | exact Source.holMlStringWitness_opToDisplay _
    | exact Source.rangedItem₁ (by decide) (number_ranged _)
    | exact Source.rangedItem₂ (by decide) (number_ranged _) (number_ranged _)

/-- The optional name rendered by `optionName` is byte-rangeable. -/
private theorem optionName_ranged (n : Option MlString) : DisplayExprRanged (optionName n) := by
  cases n with
  | none =>
    simp only [optionName, DisplayExprRanged]
    decide
  | some s =>
    simp only [optionName, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rw [List.mem_singleton] at hc
    rw [hc]
    simp only [text, DisplayExprRanged]
    exact Source.nameRanged_byteString s

/-- The `fun<...>`/`letrec<...>` name hint is byte-rangeable. -/
private theorem nameHint_ranged (pre hint : String)
    (hpre : Flapjack.Pancake.PanLang.NameRanged pre)
    (hhint : Flapjack.Pancake.PanLang.NameRanged hint) :
    Flapjack.Pancake.PanLang.NameRanged (pre ++ "<" ++ hint ++ ">") := by
  refine Flapjack.Pancake.PanLang.nameRanged_append
    (Flapjack.Pancake.PanLang.nameRanged_append
      (Flapjack.Pancake.PanLang.nameRanged_append hpre (by decide)) hhint) (by decide)

/-- Byte-range witness for `flatToDisplay`: every label is ASCII, the traced
    items keep their trace but carry only ranged payloads, and every nested
    expression, clause and function body is ranged by the induction hypothesis. -/
theorem holMlStringWitness_flatToDisplay (e : FlatLang.Exp) :
    DisplayExprRanged (flatToDisplay e) := by
  refine expression.induct
    (motive1 := fun e => DisplayExprRanged (flatToDisplay e))
    (motive2 := fun fs => ∀ d ∈ functions fs, DisplayExprRanged d)
    (motive3 := fun cs => ∀ d ∈ clauses cs, DisplayExprRanged d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ e
  · intro t e ih
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro t e cases ihE ihCs
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihE
    · exact ihCs child hc
  · intro t a
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    simp at hc
  · intro t id es ihs
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact holMlStringWitness_optConToDisplay id
    · exact Source.forall_mem_map_display expression es ihs child hc
  · intro t n
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (by
      simp only [text, DisplayExprRanged]
      exact Source.nameRanged_byteString n)
  · intro hint n e ih
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨nameHint_ranged "fun" (Source.byteString hint) (by decide)
      (Source.nameRanged_byteString hint), ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [text, DisplayExprRanged]
      exact Source.nameRanged_byteString n
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact ih
  · intro t o es ihs
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact holMlStringWitness_flatOpToDisplay o
    · exact Source.forall_mem_map_display expression es ihs child hc
  · intro t a b c iha ihb ihc
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact iha
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact ihb
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihc
  · intro t e cases ihE ihCs
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ihE
    · exact ihCs child hc
  · intro t n a b iha ihb
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact optionName_ranged n
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact iha
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihb
  · intro hint fs e ihFs ihE
    simp only [flatToDisplay, expression, traced, DisplayExprRanged]
    refine ⟨nameHint_ranged "letrec" (Source.byteString hint) (by decide)
      (Source.nameRanged_byteString hint), ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Source.displayExprRanged_tuple ihFs
    · rw [List.mem_singleton] at hc
      rw [hc]
      exact ihE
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
        exact Source.nameRanged_byteString m
      · rcases List.mem_cons.mp hc with rfl | hc
        · simp only [text, DisplayExprRanged]
          exact Source.nameRanged_byteString n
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
      · exact holMlStringWitness_flatPatToDisplay p
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihE
    · exact ihRest d hd


/-- Byte-range witness for `flatToStrs`: every rendered expression tree. -/
theorem holStrTreeWitness_flatToStrs (es : List FlatLang.Exp) :
    ∀ e ∈ es, DisplayStrTreeRanged (displayToStrTree (flatToDisplay e)) := by
  intro e he
  exact displayToStrTree_ranged (holMlStringWitness_flatToDisplay e)
end Flapjack.Compiler.Backend.PresLang.Flat
