module

public import Flapjack.Compiler.Backend.PresLang.Bvl
public import Flapjack.Compiler.Backend.Bvi.Syntax

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! BVI explorer display following `bvi_to_display_def`,
`bvi_fun_to_display_def`, and `bvi_to_strs_def` in `presLangScript.sml`.
The two display definitions are tagged with the empty `names_as_string`
qualifier: the HOL `mlstring` payloads are rendered as Lean `String`s with no
named identifier binder, and `holMlStringWitness_bviToDisplay` /
`holMlStringWitness_bviFunToDisplay` prove every payload byte-rangeable.  The
`bvi_to_strs_def` rendering and the explorer wiring remain untagged. -/
namespace Flapjack.Compiler.Backend.PresLang.Bvi
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend

local instance (s : String) : Decidable (Flapjack.Pancake.PanLang.NameRanged s) :=
  List.decidableBAll (fun c : Char => c.toNat < 256) s.toList

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def varDisplay (n : Nat) : DisplayExpr := .string (Clos.varName n)

mutual
/-- Render BVI expressions, including handlers and multi-result calls. -/
def expression (names : Spt MlString) (height : Nat) : Bvi.Exp → DisplayExpr
  | .var n => item "var" [varDisplay (height - n - 1)]
  | .ifThenElse a b c => item "if" [expression names height a, expression names height b, expression names height c]
  | .let es e => .list (.string "let" :: (bindings names height (es.length - 1) es ++ [expression names (height + es.length) e]))
  | .raise e => item "raise" [expression names height e]
  | .tick e => item "tick" [expression names height e]
  | .call _ dest es handler => item "call" (.string (Clos.attachName names dest) ::
      (es.map (expression names height) ++ match handler with
       | none => []
       | some e => [item "handler" [varDisplay height, .string "->", expression names (height + 1) e]]))
  | .force loc n => item "force" [varDisplay (height - n - 1), .string (Clos.attachName names (some loc))]
  | .op o es => item "op" (Clos.op names o :: es.map (expression names height))
  | .return es => item "return" (es.map (expression names height))
  | .letCall rets _ dest es body => .list [.string "letcall",
      item "call" (.string (Clos.attachName names (some dest)) :: es.map (expression names height)),
      .tuple ((List.range rets).reverse.map (fun i => varDisplay (height + i))),
      expression names (height + rets) body]
termination_by e => sizeOf e

private def bindings (names : Spt MlString) (height index : Nat) : List Bvi.Exp → List DisplayExpr
  | [] => []
  | e :: es => .tuple [varDisplay (height + index), .string "<-", expression names height e] ::
      bindings names height (index - 1) es
termination_by es => sizeOf es
end

/-- HOL `bvi_to_display_def` (`presLangScript.sml:836`): the BVI expression.
    The `mlstring` payloads have no named binder, so the qualifier uses empty
    lists; `holMlStringWitness_bviToDisplay` proves the tree byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bvi_to_display_def" 836
  (names_as_string := []) (names_as_string_boundary := [])]
def bviToDisplay (names : Spt MlString) (height : Nat) (e : Bvi.Exp) : DisplayExpr :=
  expression names height e

/-- A single de Bruijn name display is byte-rangeable. -/
private theorem varDisplay_ranged (n : Nat) : DisplayExprRanged (varDisplay n) := by
  simp only [varDisplay, DisplayExprRanged]
  exact Clos.nameRanged_varName n

/-- Byte-range witness for `bviToDisplay`: the tags are ASCII, de Bruijn names
    are byte-rangeable by `Clos.nameRanged_varName`, labels by
    `holMlStringWitness_attachName`, operators by
    `Clos.holMlStringWitness_closOpToDisplay`, and handlers are recursive
    children at height plus one. -/
theorem holMlStringWitness_bviToDisplay (names : Spt MlString) (height : Nat)
    (e : Bvi.Exp) : DisplayExprRanged (bviToDisplay names height e) := by
  refine expression.induct
    (motive1 := fun height e => DisplayExprRanged (bviToDisplay names height e))
    (motive2 := fun height index es => ∀ d ∈ bindings names height index es, DisplayExprRanged d)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ height e
  · intro height n
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) (varDisplay_ranged _)
  · intro height a b c iha ihb ihc
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₃ (by decide) iha ihb ihc
  · intro height es e ihs ihE
    simp only [bviToDisplay, expression, DisplayExprRanged]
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
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro height e ih
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₁ (by decide) ih
  · intro height a dest es handler ihs ihHandler
    rw [bviToDisplay, expression.eq_def]
    dsimp only
    simp only [item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      exact Clos.holMlStringWitness_attachName names dest
    · cases handler with
      | none =>
        rw [List.append_nil] at hc
        exact Source.forall_mem_map_display (expression names height) es ihs child hc
      | some e =>
        rw [List.mem_append] at hc
        rcases hc with hc | hc
        · exact Source.forall_mem_map_display (expression names height) es ihs child hc
        · rw [List.mem_singleton] at hc
          rw [hc]
          simp only [DisplayExprRanged]
          exact Source.rangedItem₃ (by decide) (varDisplay_ranged _)
            (by
              simp only [DisplayExprRanged]
              decide) ihHandler
  · intro height loc n
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    exact Source.rangedItem₂ (by decide) (varDisplay_ranged _) (by
      simp only [DisplayExprRanged]
      exact Clos.holMlStringWitness_attachName names (some loc))
  · intro height o es ihs
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact Clos.holMlStringWitness_closOpToDisplay names o
    · exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height es ihs
    simp only [bviToDisplay, expression, item, DisplayExprRanged]
    refine ⟨by decide, ?_⟩
    intro child hc
    exact Source.forall_mem_map_display (expression names height) es ihs child hc
  · intro height rets a dest es body ihs ihBody
    simp only [bviToDisplay, expression, DisplayExprRanged]
    intro child hc
    rcases List.mem_cons.mp hc with rfl | hc
    · simp only [DisplayExprRanged]
      decide
    · rcases List.mem_cons.mp hc with rfl | hc
      · simp only [item, DisplayExprRanged]
        refine ⟨by decide, ?_⟩
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc
        · simp only [DisplayExprRanged]
          exact Clos.holMlStringWitness_attachName names (some dest)
        · exact Source.forall_mem_map_display (expression names height) es ihs c hc
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact Source.displayExprRanged_tuple
            (Source.forall_mem_map_display (fun i => varDisplay (height + i))
              (List.range rets).reverse
              (fun i _ => varDisplay_ranged (height + i)))
        · rw [List.mem_singleton] at hc
          rw [hc]
          exact ihBody
  · intro height index d hd
    rw [bindings.eq_def] at hd
    dsimp only at hd
    simp at hd
  · intro height index e es ihE ihRest d hd
    rw [bindings.eq_def] at hd
    dsimp only at hd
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

/-- HOL `bvi_fun_to_display_def` (`presLangScript.sml:888`): a BVI function is
its `func` tag, its resolved name, the reversed argument names and the body at the
argument arity.  The `mlstring` payloads have no named binder, so the qualifier
uses empty lists; `holMlStringWitness_bviFunToDisplay` proves it byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bvi_fun_to_display_def" 888
  (names_as_string := []) (names_as_string_boundary := [])]
def bviFunToDisplay (names : Spt MlString) (f : Nat × Nat × Bvi.Exp) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    .tuple ((List.range f.2.1).reverse.map varDisplay), expression names f.2.1 f.2.2]

/-- Byte-range witness for `bviFunToDisplay`: the ASCII tag, the label by
    `holMlStringWitness_attachName`, the de Bruijn argument names and the body
    by `holMlStringWitness_bviToDisplay`. -/
theorem holMlStringWitness_bviFunToDisplay (names : Spt MlString)
    (f : Nat × Nat × Bvi.Exp) : DisplayExprRanged (bviFunToDisplay names f) := by
  obtain ⟨n, argc, body⟩ := f
  simp only [bviFunToDisplay, DisplayExprRanged]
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
        exact holMlStringWitness_bviToDisplay names argc body

/-- Render BVI functions in input order using the original label table. -/
def programs (names : Spt MlString) (functions : List (Nat × Nat × Bvi.Exp)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (bviFunToDisplay names f))) functions

/-- Encode the byte-valued display text without UTF-8 expansion. -/
def programBytes (names : Spt MlString) (functions : List (Nat × Nat × Bvi.Exp)) : List HolChar :=
  (programs names functions).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `bvi_to_strs_def` (`presLangScript.sml:1523`): render the BVI functions
    with CakeML's two-newline separator. The separator and every payload are
    rendered with Lean `String` through the reviewed
    `mapAppendDisplayStrings`/`displayStrTreeToStrings`/`displayToStrTree`
    layer, so the declaration carries the `str_tree_as_strings` qualifier;
    `holStrTreeWitness_bviToStrs` proves every fragment byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bvi_to_strs_def" 1523
  (str_tree_as_strings)]
def bviToStrs (names : Spt MlString) (fs : List (Nat × Nat × Bvi.Exp)) : List String :=
  programs names fs


/-- Byte-range witness for `bviToStrs`: every rendered function tree. -/
theorem holStrTreeWitness_bviToStrs (names : Spt MlString) (fs : List (Nat × Nat × Bvi.Exp)) :
    ∀ f ∈ fs, DisplayStrTreeRanged (displayToStrTree (bviFunToDisplay names f)) := by
  intro f hf
  exact displayToStrTree_ranged (holMlStringWitness_bviFunToDisplay names f)
end Flapjack.Compiler.Backend.PresLang.Bvi
