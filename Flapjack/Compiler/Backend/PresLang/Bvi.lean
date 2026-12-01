module

public import Flapjack.Compiler.Backend.PresLang.Bvl
public import Flapjack.Compiler.Backend.Bvi.Syntax

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! BVI explorer display following `bvi_to_display_def`,
`bvi_fun_to_display_def`, and `bvi_to_strs_def` in `presLangScript.sml`.
It remains untagged because the display tree uses Lean strings in place of
HOL `mlstring`; byte encoding correspondence and explorer wiring remain open. -/
namespace Flapjack.Compiler.Backend.PresLang.Bvi
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend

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
    Untagged for the module's `String`-versus-`mlstring` reason. -/
def bviToDisplay (names : Spt MlString) (height : Nat) (e : Bvi.Exp) : DisplayExpr :=
  expression names height e

/-- HOL `bvi_fun_to_display_def` (`presLangScript.sml:888`): a BVI function is
its `func` tag, its resolved name, the reversed argument names and the body at the
argument arity. -/
def bviFunToDisplay (names : Spt MlString) (f : Nat × Nat × Bvi.Exp) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    .tuple ((List.range f.2.1).reverse.map varDisplay), expression names f.2.1 f.2.2]

/-- Render BVI functions in input order using the original label table. -/
def programs (names : Spt MlString) (functions : List (Nat × Nat × Bvi.Exp)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (bviFunToDisplay names f))) functions

/-- Encode the byte-valued display text without UTF-8 expansion. -/
def programBytes (names : Spt MlString) (functions : List (Nat × Nat × Bvi.Exp)) : List HolChar :=
  (programs names functions).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `bvi_to_strs_def` (`presLangScript.sml:1523`): render the BVI functions
    with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def bviToStrs (names : Spt MlString) (fs : List (Nat × Nat × Bvi.Exp)) : List String :=
  programs names fs

end Flapjack.Compiler.Backend.PresLang.Bvi
