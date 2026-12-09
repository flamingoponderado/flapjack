module

public import Flapjack.Compiler.Backend.PresLang.Clos
public import Flapjack.Misc.AppList
public import Flapjack.Misc.Sptree.ToAList
public import Flapjack.Compiler.Backend.DataLang.Syntax
public import Flapjack.Pancake.PanLang.NameRangedToString

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! Data-language explorer display corresponding to `data_seqs_def`,
`data_prog_to_display_def`, `data_fun_to_display_def` and `data_to_strs_def`
in `cakeml/compiler/backend/presLangScript.sml`. The basic display
constructors are tagged under `names_as_string`/`names_as_string_boundary`
with byte-range witnesses (`DisplayExprRanged`); the program printers that
build on the fuel-based walk remain untagged, as byte encoding of their
nested payloads and the explorer wiring are still open. -/
namespace Flapjack.Compiler.Backend.PresLang.Data
open Flapjack.Basis.Pure.MlString Flapjack.Compiler.Backend
open Flapjack.Pancake.PanLang

private def item (name : String) (xs : List DisplayExpr) : DisplayExpr := .item none name xs
private def number (n : Nat) : DisplayExpr := .string (toString n)
private def nums (ns : List Nat) : DisplayExpr := .tuple (ns.map number)
private def optional (f : α → DisplayExpr) : Option α → DisplayExpr
  | none => .string "none"
  | some x => item "some" [f x]

/-! ## `presLangScript.sml` display constructors

These are the named display definitions from `presLangScript.sml:14-50`.
HOL's `sExp` payloads are `mlstring` while the shared display tree uses Lean
`String`, so each carries the `names_as_string` qualifier: identifier binders
that end up as tree payloads are listed in `names_as_string_boundary` and come
with a `holMlStringWitness_<decl>` establishing `DisplayExprRanged` on the
result. The tree-level predicate requires every payload string to be
byte-rangeable (`NameRanged`), the Lean counterpart of HOL's 8-bit `char` list. -/

/-- HOL `empty_item_def` (`presLangScript.sml:14`): the item with no children. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "empty_item_def"
  (names_as_string := [name]) (names_as_string_boundary := [name])]
def emptyItem (name : String) : DisplayExpr := .string name

/-- HOL `num_to_display_def` (`presLangScript.sml:18`): a `num` printed in
    decimal. The only carrier difference is HOL's `mlstring` payload rendered as
    Lean `String`; no named binder carries it, so the qualifier is written with
    empty lists. The decimal payload is byte-rangeable by `nameRanged_toString`
    and `holMlStringWitness_numToDisplay` states that over the display tree. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])]
def numToDisplay (n : Nat) : DisplayExpr := number n

/-- HOL `int_to_display_def` (`presLangScript.sml:22`): an integer printed in
    decimal. Same empty-list form as `numToDisplay`; the signed decimal payload
    is byte-rangeable by `nameRanged_toString_int`. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "int_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])]
def intToDisplay (i : Int) : DisplayExpr := .string (toString i)

/-- HOL `string_imp_def` (`presLangScript.sml:26`): a bare string display. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "string_imp_def"
  (names_as_string := [s]) (names_as_string_boundary := [s])]
def stringImp (s : String) : DisplayExpr := .string s

/-- HOL `item_with_num_def` (`presLangScript.sml:30`): a named item with one
    numeric child. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "item_with_num_def"
  (names_as_string := [name]) (names_as_string_boundary := [name])]
def itemWithNum (name : String) (n : Nat) : DisplayExpr := item name [numToDisplay n]

/-- HOL `item_with_nums_def` (`presLangScript.sml:34`): a named item with
    numeric children. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "item_with_nums_def"
  (names_as_string := [name]) (names_as_string_boundary := [name])]
def itemWithNums (name : String) (ns : List Nat) : DisplayExpr :=
  item name (ns.map numToDisplay)

/-- HOL `bool_to_display_def` (`presLangScript.sml:38`): a boolean as a named
    item. The `True`/`False` literals are `mlstring` in HOL and `String` here and
    no named binder carries them, so the qualifier uses empty lists;
    `holMlStringWitness_boolToDisplay` proves the two literals byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "bool_to_display_def"
  (names_as_string := []) (names_as_string_boundary := [])]
def boolToDisplay (b : Bool) : DisplayExpr :=
  emptyItem (if b then "True" else "False")

/-- HOL `separate_lines_def` (`presLangScript.sml:48`): the named item whose
    children are the given display expressions, after a `String name` header. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "separate_lines_def"
  (names_as_string := [name]) (names_as_string_boundary := [name])]
def separateLines (name : String) (xs : List DisplayExpr) : DisplayExpr :=
  .list (.string name :: xs)

/-- HOL `add_name_hint_def` (`presLangScript.sml:478`): a name hint bracketed
    with angle brackets. Both identifiers become the output payload, so both
    are byte-observable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "add_name_hint_def" 478
  (names_as_string := [pre, nameHint]) (names_as_string_boundary := [pre, nameHint])]
def addNameHint (pre nameHint : String) : String :=
  pre ++ "<" ++ nameHint ++ ">"

/-- HOL `commas_def` (`presLangScript.sml:682`): join display strings with
    commas, leaving a single element unseparated. The parameter is an
    `mlstring list` in HOL and a `List String` here, and no named binder carries
    the payload, so the qualifier uses empty lists;
    `holMlStringWitness_commas` proves the joined output byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "commas_def" 682
  (names_as_string := []) (names_as_string_boundary := [])]
def commas : List String → String
  | [] => ""
  | [x] => x
  | x :: xs => x ++ "," ++ commas xs

/-- Byte-range witness for `commas`: joining byte-rangeable fragments with the
    ASCII comma stays byte-rangeable. -/
theorem holMlStringWitness_commas : ∀ (xs : List String),
    (∀ s ∈ xs, NameRanged s) → NameRanged (commas xs)
  | [], _ => by simp [commas, NameRanged]
  | [x], h => by simpa [commas] using h x (by simp)
  | x :: y :: ys, h => by
    have hstep : NameRanged (x ++ "," ++ commas (y :: ys)) :=
      nameRanged_append
        (nameRanged_append (h x (by simp)) (by decide : NameRanged ","))
        (holMlStringWitness_commas (y :: ys)
          (fun s hs => h s (List.mem_cons_of_mem x hs)))
    simpa [commas] using hstep

/-- HOL `num_set_to_display_def` (`presLangScript.sml:898`): the live set as a
brace-delimited string of its keys in ascending numeric order, enumerated by
`sptree$toSortedAList`. The only carrier difference is HOL's `mlstring` payload
rendered as Lean `String`; no named binder carries it, so the qualifier uses
empty lists, and `holMlStringWitness_numSetToDisplay` proves the result
byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_set_to_display_def" 898
  (names_as_string := []) (names_as_string_boundary := [])]
def numSetToDisplay {α : Type} (ns : Spt α) : DisplayExpr :=
  .string ("{" ++ commas (((sptToSortedAList ns).map Prod.fst).map toString) ++ "}")

/-- Byte-range witness for `numSetToDisplay`: braces and commas are ASCII and
every key is printed by the byte-rangeable decimal `toString`. -/
theorem holMlStringWitness_numSetToDisplay {α : Type} (ns : Spt α) :
    DisplayExprRanged (numSetToDisplay ns) := by
  unfold numSetToDisplay DisplayExprRanged
  refine nameRanged_append (nameRanged_append (by decide) ?_) (by decide)
  exact holMlStringWitness_commas _ (fun x hx => by
    rw [List.mem_map] at hx
    obtain ⟨n, -, rfl⟩ := hx
    exact nameRanged_toString n)

/-- HOL `num_sets_to_display_def` (`presLangScript.sml:1345`): a pair of live
sets printed as a two-element tuple. The only carrier difference is HOL's
`mlstring` payload rendered as Lean `String`; no named binder carries it, so
the qualifier uses empty lists, and `holMlStringWitness_numSetsToDisplay`
proves the result byte-rangeable. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "num_sets_to_display_def" 1345
  (names_as_string := []) (names_as_string_boundary := [])]
def numSetsToDisplay {α β : Type} (p : Spt α × Spt β) : DisplayExpr :=
  .tuple [numSetToDisplay p.1, numSetToDisplay p.2]

/-- Byte-range witness for `numSetsToDisplay`: both components are byte-rangeable
live-set renderings. -/
theorem holMlStringWitness_numSetsToDisplay {α β : Type} (p : Spt α × Spt β) :
    DisplayExprRanged (numSetsToDisplay p) := by
  obtain ⟨l, r⟩ := p
  unfold numSetsToDisplay DisplayExprRanged
  intro child hchild
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hchild
  rcases hchild with rfl | rfl
  · exact holMlStringWitness_numSetToDisplay l
  · exact holMlStringWitness_numSetToDisplay r

/-- Flatten nested sequences in source order, using an accumulator so that
deeply nested programs do not require repeated list concatenation. -/
def seqs (p : DataLang.Prog) (tail : List DataLang.Prog) : List DataLang.Prog :=
  match p with
  | .seq a b => seqs a (seqs b tail)
  | _ => p :: tail

/-- Original `data_seqs_def` (`presLangScript.sml:905`): the `Seq` spine as an
    `app_list` of its nodes, `Append` for `Seq` and `List [z]` otherwise. -/
@[hol "cakeml/compiler/backend/presLangScript.sml" "data_seqs_def"]
def dataSeqs : DataLang.Prog → AppList DataLang.Prog
  | .seq x y => .append (dataSeqs x) (dataSeqs y)
  | z => .list [z]

private def returns (r : List Nat × NumSet) : DisplayExpr :=
  .tuple [nums r.1, numSetToDisplay r.2]
private def forceReturn (r : Nat × NumSet) : DisplayExpr :=
  .tuple [number r.1, numSetToDisplay r.2]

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
    | .assign n op args live =>
        .tuple [number n, .string ":=", Clos.op names op, nums args,
          optional numSetToDisplay live]
    | .seq a b => .list (.string "seq" :: programs fuel names (seqs a (seqs b [])))
    | .ifThenElse n a b => item "if" [number n, program fuel names a, program fuel names b]
    | .makeSpace n live => item "make_space" [number n, numSetToDisplay live]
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

/-- Byte-range witness for `emptyItem`: the single payload is the input name. -/
theorem holMlStringWitness_emptyItem (name : String) (hname : NameRanged name) :
    DisplayExprRanged (emptyItem name) := by
  simpa [emptyItem, DisplayExprRanged] using hname

/-- Byte-range witness for `numToDisplay`: decimal digits from `toString`. -/
theorem holMlStringWitness_numToDisplay (n : Nat) :
    DisplayExprRanged (numToDisplay n) := by
  simp only [numToDisplay, number, DisplayExprRanged]
  exact nameRanged_toString n

/-- Byte-range witness for `intToDisplay`: a sign and decimal digits. -/
theorem holMlStringWitness_intToDisplay (i : Int) :
    DisplayExprRanged (intToDisplay i) := by
  simp only [intToDisplay, DisplayExprRanged]
  exact nameRanged_toString_int i

/-- Byte-range witness for `stringImp`: the single payload is the input string. -/
theorem holMlStringWitness_stringImp (s : String) (hs : NameRanged s) :
    DisplayExprRanged (stringImp s) := by
  simpa [stringImp, DisplayExprRanged] using hs

/-- Byte-range witness for `itemWithNum`: the name and the decimal child. -/
theorem holMlStringWitness_itemWithNum (name : String) (n : Nat) (hname : NameRanged name) :
    DisplayExprRanged (itemWithNum name n) := by
  simp only [itemWithNum, item, DisplayExprRanged]
  refine ⟨hname, ?_⟩
  intro c hc
  rw [List.mem_singleton] at hc
  rw [hc]
  exact holMlStringWitness_numToDisplay n

/-- Byte-range witness for `itemWithNums`: the name and every decimal child. -/
theorem holMlStringWitness_itemWithNums (name : String) (ns : List Nat)
    (hname : NameRanged name) :
    DisplayExprRanged (itemWithNums name ns) := by
  simp only [itemWithNums, item, DisplayExprRanged]
  refine ⟨hname, ?_⟩
  intro c hc
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
  exact holMlStringWitness_numToDisplay a

/-- Byte-range witness for `addNameHint`: the two inputs plus the ASCII angle
    brackets. -/
theorem holMlStringWitness_addNameHint (pre nameHint : String)
    (hpre : NameRanged pre) (hnameHint : NameRanged nameHint) :
    NameRanged (addNameHint pre nameHint) := by
  rw [addNameHint]
  exact nameRanged_append
    (nameRanged_append (nameRanged_append hpre (by decide : NameRanged "<")) hnameHint)
    (by decide : NameRanged ">")

/-- Byte-range witness for `boolToDisplay`: the `True`/`False` literals are
    ASCII. -/
theorem holMlStringWitness_boolToDisplay (b : Bool) :
    DisplayExprRanged (boolToDisplay b) := by
  cases b
  · show DisplayExprRanged (emptyItem "False")
    simp [emptyItem, DisplayExprRanged]
    decide
  · show DisplayExprRanged (emptyItem "True")
    simp [emptyItem, DisplayExprRanged]
    decide

/-- Byte-range witness for `separateLines`: the header name and the given
    children. -/
theorem holMlStringWitness_separateLines (name : String) (xs : List DisplayExpr)
    (hname : NameRanged name) (hxs : ∀ x ∈ xs, DisplayExprRanged x) :
    DisplayExprRanged (separateLines name xs) := by
  simp only [separateLines, DisplayExprRanged, List.mem_cons]
  intro child hc
  rcases hc with h | h
  · rw [h]
    simpa [DisplayExprRanged] using hname
  · exact hxs child h

end Flapjack.Compiler.Backend.PresLang.Data
