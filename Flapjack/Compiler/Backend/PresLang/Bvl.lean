module

public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.Bvl.Syntax

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! BVL explorer display following `bvl_to_display_def`,
`bvl_fun_to_display_def`, and `bvl_to_strs_def` in `presLangScript.sml`.
It remains untagged because the shared display tree uses Lean strings in
place of HOL `mlstring`; byte encoding correspondence and explorer wiring
remain open. -/
namespace Flapjack.Compiler.Backend.PresLang.Bvl
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend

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
    Untagged for the module's `String`-versus-`mlstring` reason. -/
def bvlToDisplay (names : Spt MlString) (height : Nat) (e : Bvl.Exp) : DisplayExpr :=
  expression names height e

/-- HOL `bvl_fun_to_display_def` (`presLangScript.sml:819`): a BVL function is
its `func` tag, its resolved name, the reversed argument names and the body at the
argument arity. -/
def bvlFunToDisplay (names : Spt MlString) (f : Nat × Nat × Bvl.Exp) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    .tuple ((List.range f.2.1).reverse.map varDisplay), expression names f.2.1 f.2.2]

/-- Render BVL functions in input order using the original label table. -/
def programs (names : Spt MlString) (functions : List (Nat × Nat × Bvl.Exp)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (bvlFunToDisplay names f))) functions

/-- Encode the byte-valued display text without UTF-8 expansion. -/
def programBytes (names : Spt MlString) (functions : List (Nat × Nat × Bvl.Exp)) : List HolChar :=
  (programs names functions).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `bvl_to_strs_def` (`presLangScript.sml:1506`): render the BVL functions
    with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def bvlToStrs (names : Spt MlString) (fs : List (Nat × Nat × Bvl.Exp)) : List String :=
  programs names fs

end Flapjack.Compiler.Backend.PresLang.Bvl
