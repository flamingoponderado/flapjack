module

public import Flapjack.Basis.Pure.MlInt
public import Flapjack.Compiler.Backend.PresLang.Hex
public import Flapjack.Misc.AppList

@[expose] public section

/-!
# CakeML `jsonLang` objects and their textual rendering

Counterparts of the `obj` datatype and the `encode_str`/`json_to_mlstring`
definitions from `cakeml/compiler/backend/jsonLangScript.sml`.  The carriers are
the reviewed `MlString = implode string` and `HolChar = BitVec 8` models, the
reviewed `AppList` (`app_list`) concatenation tree (`jsonConcatWith` is
`concat_with`), and the reviewed `mlint` renderings: HOL's `toString` on `num`
is `numToStr` (`mlintScript.sml:115` overloads `toString` to `num_to_str`) and
HOL's `toString` on `int` is `holToString`.
-/

namespace Flapjack.Compiler.Backend.JsonLang

open Flapjack.Basis.Pure.MlString
open Flapjack.Basis.Pure.MlInt
open Flapjack.Compiler.Backend.PresLang.Hex

/-- Original `obj` (`jsonLangScript.sml:17-24`): a JSON value is an object with
a list of name/value members, an array, a string, an integer, a boolean, or
null.  HOL's `int` payload is Lean `Int` and the member list pairs an
`mlstring` name with an `obj`. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "obj"]
inductive Json where
  | object (members : List (MlString × Json))
  | array (objects : List Json)
  | string (value : MlString)
  | int (value : Int)
  | bool (value : Bool)
  | null
  deriving Repr

/-- Original `encode_str_def`: JSON-encode a string, leaving printable
characters unchanged and escaping the rest either as `\uXXXX` (unicode) or as a
backslash followed by the decimal character code.  Both HOL `concat`s are
`mlstring$concat`, since every branch of the `MAP` yields an `mlstring`. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "encode_str_def"]
def encodeStr (unicode : Bool) (s : MlString) : MlString :=
  let s2 := MlString.explode s
  if s2.all printable then s
  else
    MlString.concat (s2.map fun c =>
      if printable c then MlString.implode [c]
      else if unicode then
        MlString.implode
          (BitVec.ofNat 8 92 :: BitVec.ofNat 8 117 :: (nRevHexDigs 4 c.toNat).reverse)
      else MlString.concat [ofString "\\", numToStr c.toNat])

mutual

/-- Original `json_to_mlstring_def` first clause: render a JSON value as an
`app_list` of `mlstring` pieces, with members separated by commas. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "json_to_mlstring_def"]
def jsonToMlstring (obj : Json) : AppList MlString :=
  match obj with
  | .object members =>
    .append (.append (.list [ofString "{"])
      (jsonConcatWith (members.map memToString) (.list [ofString ","])))
      (.list [ofString "}"])
  | .array objects =>
    .append (.append (.list [ofString "["])
      (jsonConcatWith (objects.map jsonToMlstring) (.list [ofString ","])))
      (.list [ofString "]"])
  | .string s => .list [ofString "\"", encodeStr true s, ofString "\""]
  | .int i => .list [holToString i]
  | .bool b => .list [if b then ofString "true" else ofString "false"]
  | .null => .list [ofString "null"]
termination_by sizeOf obj
decreasing_by
  all_goals simp_wf
  all_goals (have := List.sizeOf_lt_of_mem (by assumption))
  all_goals omega

/-- Original `json_to_mlstring_def` second clause (`mem_to_string`): render one
`"name":value` member. -/
@[hol "cakeml/compiler/backend/jsonLangScript.sml" "json_to_mlstring_def"]
def memToString (member : MlString × Json) : AppList MlString :=
  let (n, obj) := member
  .append (.list [ofString "\"", n, ofString "\":"]) (jsonToMlstring obj)
termination_by sizeOf member
decreasing_by
  all_goals simp_wf
  all_goals omega

end

end Flapjack.Compiler.Backend.JsonLang
