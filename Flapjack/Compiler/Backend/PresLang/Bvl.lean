module

public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.Bvl.Syntax

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! BVL explorer display following `bvl_to_display_def`,
`bvl_fun_to_display_def`, and `bvl_to_strs_def` in `presLangScript.sml`.
The two display definitions are tagged with the empty `names_as_string`
qualifier: the HOL `mlstring` payloads are rendered as Lean `String`s with no
named identifier binder, and `holMlStringWitness_bvlToDisplay` /
`holMlStringWitness_bvlFunToDisplay` prove every payload byte-rangeable.  The
`bvl_to_strs_def` rendering and the explorer wiring remain untagged. -/
namespace Flapjack.Compiler.Backend.PresLang.Bvl
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def varDisplay (n : Nat) : DisplayExpr := .string (Clos.varName n)

mutual
/-- Render BVL expressions, including their de Bruijn variable names. -/
def expression (names : Spt MlString) (height : Nat) : Bvl.Exp → DisplayExpr
  | .var n => item "var" [varDisplay (height - n - 1)]
  | .ifThenElse a b c => item "if" [expression names height a, expression names height b, expression names height c]
  | .let es e => .list (.string "let" :: (bindings names height (es.length - 1) es ++ [expression names (height + es.length) e]))
  | .raise e => item "raise" [expression names height e]
  | .tick e => item "tick" [expression names height e]
  | .handle a b => item "handle" [expression names height a, varDisplay height, expression names (height + 1) b]
  | .call _ dest es => item "call" (.string (Clos.attachName names dest) :: es.map (expression names height))
  | .force loc n => item "force" [varDisplay (height - n - 1), .string (Clos.attachName names (some loc))]
  | .op o es => item "op" (Clos.op names o :: es.map (expression names height))
termination_by e => sizeOf e

private def bindings (names : Spt MlString) (height index : Nat) : List Bvl.Exp → List DisplayExpr
  | [] => []
  | e :: es => .tuple [varDisplay (height + index), .string "<-", expression names height e] ::
      bindings names height (index - 1) es
termination_by es => sizeOf es
end

/-- HOL `bvl_to_display_def` (`presLangScript.sml:776`): the BVL expression.
    The `mlstring` payloads have no named binder, so the qualifier uses empty
    lists; `holMlStringWitness_bvlToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bvl_to_display_def" 776
  (names_as_string := []) (names_as_string_boundary := [])]
def bvlToDisplay (names : Spt MlString) (height : Nat) (e : Bvl.Exp) : DisplayExpr :=
  expression names height e

/-- A single de Bruijn name display is byte-rangeable. -/
private theorem varDisplay_ranged (n : Nat) : DisplayExprRanged (varDisplay n) := by
  simp only [varDisplay, DisplayExprRanged]
  exact Clos.nameRanged_varName n

/-- Byte-range witness for `bvlToDisplay`: the tags are ASCII, de Bruijn names
    are byte-rangeable by `Clos.nameRanged_varName`, labels by
    `holMlStringWitness_attachName`, and operators by
    `Clos.holMlStringWitness_closOpToDisplay`. -/
theorem holMlStringWitness_bvlToDisplay (names : Spt MlString) (height : Nat)
    (e : Bvl.Exp) : DisplayExprRanged (bvlToDisplay names height e) := by
  refine expression.induct
    (motive1 := fun height e => DisplayExprRanged (bvlToDisplay names height e))
    (motive2 := fun height index es => ∀ d ∈ bindings names height index es, DisplayExprRanged d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ height e
  · intro height n
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (varDisplay_ranged _)
  · intro height a b c iha ihb ihc
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₃ (by decide) iha ihb ihc
  · intro height es e ihs ihE
    simp only [bvlToDisplay, expression, DisplayExprRanged]
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      decide
    · rw [List.mem_append] at hc
      rcases hc with hc | hc
      · exact ihs child hc
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact ihE
  · intro height e ih
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro height e ih
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro height a b iha ihb
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₃ (by decide) iha (varDisplay_ranged _) ihb
  · intro height a dest es ihs
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      exact Clos.holMlStringWitness_attachName names dest
    · exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height loc n
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₂ (by decide) (varDisplay_ranged _) (by
      simp only [DisplayExprRanged]
      exact Clos.holMlStringWitness_attachName names (some loc))
  · intro height o es ihs
    simp only [bvlToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Clos.holMlStringWitness_closOpToDisplay names o
    · exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height index d hd
    simp only [bindings] at hd
    exact absurd hd (List.not_mem_nil)
  · intro height index e es ihE ihRest d hd
    simp only [bindings] at hd
    rcases List.mem_cons.mp hd with rfl | hd
    · refine Source.displayExprRanged_tuple ?_
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact varDisplay_ranged _
      · rcases List.mem_cons.mp hd with rfl | hd
        · simp only [DisplayExprRanged]
          decide
        · rw [List.mem_singleton] at hd
          rw [hd]
          exact ihE
    · exact ihRest d hd

/-- HOL `bvl_fun_to_display_def` (`presLangScript.sml:819`): a BVL function is
its `func` tag, its resolved name, the reversed argument names and the body at the
argument arity.  The `mlstring` payloads have no named binder, so the qualifier
uses empty lists; `holMlStringWitness_bvlFunToDisplay` proves it byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bvl_fun_to_display_def" 819
  (names_as_string := []) (names_as_string_boundary := [])]
def bvlFunToDisplay (names : Spt MlString) (f : Nat × Nat × Bvl.Exp) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    .tuple ((List.range f.2.1).reverse.map varDisplay), expression names f.2.1 f.2.2]

/-- Byte-range witness for `bvlFunToDisplay`: the ASCII tag, the label by
    `holMlStringWitness_attachName`, the de Bruijn argument names and the body
    by `holMlStringWitness_bvlToDisplay`. -/
theorem holMlStringWitness_bvlFunToDisplay (names : Spt MlString)
    (f : Nat × Nat × Bvl.Exp) : DisplayExprRanged (bvlFunToDisplay names f) := by
  obtain ⟨n, argc, body⟩ := f
  simp only [bvlFunToDisplay, DisplayExprRanged]
  intro child hc
  rcases List.mem_cons.mp hc with rfl | hc
  · simp only [DisplayExprRanged]
    decide
  · rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      exact Clos.holMlStringWitness_attachName names (some n)
    · rcases List.mem_cons.mp hc with rfl | hc
      · exact Source.displayExprRanged_tuple
          (Source.forall_mem_map_display varDisplay (List.range argc).reverse
            (fun i _ => varDisplay_ranged i))
      · rw [List.mem_singleton] at hc
        rw [hc]
        exact holMlStringWitness_bvlToDisplay names argc body

/-- Render BVL functions in input order using the original label table. -/
def programs (names : Spt MlString) (functions : List (Nat × Nat × Bvl.Exp)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (bvlFunToDisplay names f))) functions

/-- Encode the byte-valued display text without UTF-8 expansion. -/
def programBytes (names : Spt MlString) (functions : List (Nat × Nat × Bvl.Exp)) : List HolChar :=
  (programs names functions).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `bvl_to_strs_def` (`presLangScript.sml:1506`): render the BVL functions
    with CakeML's two-newline separator. The separator and every payload are
    rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_bvlToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bvl_to_strs_def" 1506
  (str_tree_as_strings)]
def bvlToStrs (names : Spt MlString) (fs : List (Nat × Nat × Bvl.Exp)) : List String :=
  programs names fs


/-- Byte-range witness for `bvlToStrs`: every rendered function tree. -/
theorem holStrTreeWitness_bvlToStrs (names : Spt MlString) (fs : List (Nat × Nat × Bvl.Exp)) :
    ∀ f ∈ fs, DisplayStrTreeRanged (displayToStrTree (bvlFunToDisplay names f)) := by
  intro f hf
  exact displayToStrTree_ranged (holMlStringWitness_bvlFunToDisplay names f)
end Flapjack.Compiler.Backend.PresLang.Bvl
