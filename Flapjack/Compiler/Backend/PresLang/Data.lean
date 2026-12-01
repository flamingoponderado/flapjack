module

public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Compiler.Backend.DataLang.Syntax

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Data-language explorer display corresponding to `data_seqs_def`,
`data_prog_to_display_def`, `data_fun_to_display_def` and `data_to_strs_def`
in `cakeml/compiler/backend/presLangScript.sml`. This is untagged because
the shared display tree uses Lean strings rather than HOL `mlstring`; byte
encoding correspondence and explorer wiring remain open. -/
namespace Flapjack.Compiler.Backend.PresLang.Data
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def nums (ns : List Nat) : DisplayExpr := .tuple (ns.map number)
private def optional (f : α → DisplayExpr) : Option α → DisplayExpr
  | none => .string "none"
  | some x => item "some" [f x]

/-! ## `presLangScript.sml` display constructors

These are the named display definitions from `presLangScript.sml:17-70`. They
are untagged for the reason the module header gives: the shared display tree
uses Lean `String` rather than HOL `mlstring`, so `display$String`'s `mlstring`
payload is not the Lean `String` payload and the statements would need the
`names_as_string` qualifier and its byte-observability review. They are kept
here as Flapjack infrastructure for the explorer. -/

/-- HOL `empty_item_def`: the item with no children. -/
def emptyItem (name : String) : DisplayExpr := .string name

/-- HOL `num_to_display_def`: a `num` printed in decimal. -/
def numToDisplay (n : Nat) : DisplayExpr := number n

/-- HOL `int_to_display_def`: an integer printed in decimal. -/
def intToDisplay (i : Int) : DisplayExpr := .string (toString i)

/-- HOL `string_imp_def`: a bare string display. -/
def stringImp (s : String) : DisplayExpr := .string s

/-- HOL `item_with_num_def`: a named item with one numeric child. -/
def itemWithNum (name : String) (n : Nat) : DisplayExpr := item name [numToDisplay n]

/-- HOL `item_with_nums_def`: a named item with numeric children. -/
def itemWithNums (name : String) (ns : List Nat) : DisplayExpr :=
  item name (ns.map numToDisplay)

/-- HOL `bool_to_display_def`: a boolean as a named item. -/
def boolToDisplay (b : Bool) : DisplayExpr :=
  emptyItem (if b then "True" else "False")

/-- HOL `separate_lines_def`: the named item whose children are the given
    display expressions, after a `String name` header. -/
def separateLines (name : String) (xs : List DisplayExpr) : DisplayExpr :=
  .list (.string name :: xs)

/-- HOL `add_name_hint_def`: a name hint bracketed with angle brackets. -/
def addNameHint (pre nameHint : String) : String :=
  pre ++ "<" ++ nameHint ++ ">"

/-- HOL `commas_def`: join display strings with commas, leaving a single
    element unseparated. -/
def commas : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "," ++ commas xs

/-- Print the keys of a sparse live set in ascending numeric order. -/
def liveSet (s : NumSet) : DisplayExpr :=
  let keys := ((sptToAList s).map Prod.fst).mergeSort (· ≤ ·)
  .string ("{" ++ String.intercalate "," (keys.map toString) ++ "}")

/-- HOL `num_set_to_display_def` (`presLangScript.sml:898`): the live set as a
    brace-delimited string.  Untagged for the module's `String`-versus-`mlstring`
    reason. -/
def numSetToDisplay (s : NumSet) : DisplayExpr := liveSet s

/-- Flatten nested sequences in source order, using an accumulator so that
deeply nested programs do not require repeated list concatenation. -/
def seqs (p : DataLang.Prog) (tail : List DataLang.Prog) : List DataLang.Prog :=
  match p with
  | .seq a b => seqs a (seqs b tail)
  | _ => p :: tail

/-- HOL `data_seqs_def` (`presLangScript.sml:905`): flatten the nested `Seq`
    spine into the source-order list. -/
def dataSeqs (p : DataLang.Prog) : List DataLang.Prog := seqs p []

private def returns (r : List Nat × NumSet) : DisplayExpr := .tuple [nums r.1, liveSet r.2]
private def forceReturn (r : Nat × NumSet) : DisplayExpr := .tuple [number r.1, liveSet r.2]

mutual
/-- Render a DataLang program with the original depth/list fuel behavior. -/
def program : Nat → Spt MlString → DataLang.Prog → DisplayExpr
  | 0, _, _ => .string "..."
  | fuel + 1, names, p => match p with
    | .skip => .string "skip"
    | .move x y => .tuple [number x, .string ":=", number y]
    | .call r dest args handler => item "call" [optional returns r,
        .string (Clos.attachName names dest), nums args,
        match handler with
        | none => .string "none"
        | some (v, body) => item "some" [.tuple [number v, program fuel names body]]]
    | .force ret loc src => item "force" [optional forceReturn ret, number loc, number src]
    | .assign n op args live => .tuple [number n, .string ":=", Clos.op names op, nums args, optional liveSet live]
    | .seq a b => .list (.string "seq" :: programs fuel names (seqs a (seqs b [])))
    | .ifThenElse n a b => item "if" [number n, program fuel names a, program fuel names b]
    | .makeSpace n live => item "make_space" [number n, liveSet live]
    | .raise n => item "raise" [number n]
    | .return ns => item "return" [nums ns]
    | .tick => .string "tick"

private def programs : Nat → Spt MlString → List DataLang.Prog → List DisplayExpr
  | 0, _, _ => []
  | _, _, [] => []
  | fuel + 1, names, p :: ps => program fuel names p :: programs fuel names ps
end

/-- HOL `data_prog_to_display_def` (`presLangScript.sml:927`): the DataLang
    program at the given display fuel.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def dataProgToDisplay (fuel : Nat) (names : Spt MlString) (p : DataLang.Prog) : DisplayExpr :=
  program fuel names p

/-- HOL `data_fun_to_display_def` (`presLangScript.sml:984`): a DataLang function
is its `func` tag, its resolved name, its argument numbers and its body at the
original one-billion-step display fuel. -/
def dataFunToDisplay (names : Spt MlString) (f : Nat × Nat × DataLang.Prog) : DisplayExpr :=
  .tuple [.string "func", .string (Clos.attachName names (some f.1)),
    nums (List.range f.2.1), program 1000000000 names f.2.2]

/-- Render DataLang functions using the original one-billion-step display fuel. -/
def functions (names : Spt MlString) (fs : List (Nat × Nat × DataLang.Prog)) : List String :=
  mapAppendDisplayStrings (fun f =>
    displayStrTreeToStrings "\n\n" (displayToStrTree (dataFunToDisplay names f))) fs

/-- Encode byte-valued display text without UTF-8 expansion. -/
def functionBytes (names : Spt MlString) (fs : List (Nat × Nat × DataLang.Prog)) : List HolChar :=
  (functions names fs).flatMap fun fragment => fragment.toList.map (fun c => BitVec.ofNat 8 c.toNat)

/-- HOL `data_to_strs_def` (`presLangScript.sml:1540`): render the DataLang
    functions with CakeML's two-newline separator.  Untagged for the module's
    `String`-versus-`mlstring` reason. -/
def dataToStrs (names : Spt MlString) (fs : List (Nat × Nat × DataLang.Prog)) : List String :=
  functions names fs

end Flapjack.Compiler.Backend.PresLang.Data
