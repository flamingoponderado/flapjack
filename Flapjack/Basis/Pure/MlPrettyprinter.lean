module

public import Flapjack.Basis.Pure.MlInt
public import Flapjack.Basis.Pure.MlString.Escape
public import Flapjack.Basis.Pure.MlString.Prefix
public import Flapjack.Basis.Pure.MlVector
public import Flapjack.Misc.AppList

@[expose] public section

/-!
# `mlprettyprinter`: pure pretty-printing data

Counterpart of `cakeml/basis/pure/mlprettyprinterScript.sml`.  The carriers are
HOL's `pp_data = PP_Data bool (mlstring app_list)` and `default_type =
Default_Type`; `app_list` is `Flapjack.AppList` and `mlstring` is
`Flapjack.Basis.Pure.MlString.MlString`.  The `app_list` tree is built with the
same constructors and the same list-literal sugar (`[]` is `Nil`, `[x]` is
`List [x]`, `x :: y :: zs` is `Append x (Append y zs)`).

Two declarations index a string through HOL's total `strsub`: the recursive
`escape_str_app_list` and, through it, `pp_string` and `pp_char`.  Their rows
record the reviewed `holEl` rendering with `inherited_from` instead of naming it
directly.  `pp_vector` names `mlvector$toList`, whose instance renders the same
total `EL`, so it carries `total_function_inhabitants` for its element type.
-/

namespace Flapjack.Basis.Pure.MlPrettyprinter

open Flapjack.Basis.Pure.MlString
open Flapjack.Basis.Pure.MlString.MlString
open Flapjack.Basis.Pure.MlVector

/-- HOL `pp_data = PP_Data bool (mlstring app_list)`: the pretty-printed
    contents and whether they need parentheses as an application argument. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_data"]
inductive PpData where
  /-- HOL `PP_Data bool (mlstring app_list)`. -/
  | data (parens : Bool) (contents : AppList MlString) : PpData

/-- HOL `default_type = Default_Type`: a monomorphisation placeholder that
    should never appear in programs. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "default_type"]
inductive DefaultType where
  /-- HOL `Default_Type`. -/
  | defaultType : DefaultType

/-- Original `pp_token_def`: a single token, never parenthesised. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_token_def"]
def ppToken (s : MlString) : PpData := .data false (.list [s])

/-- Original `pp_fun_def`: the printing of a function value. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_fun_def"]
def ppFun : PpData := ppToken (ofString "<fun>")

/-- Original `pp_unprintable_def`: the printing of an unprintable value. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_unprintable_def"]
def ppUnprintable (s : MlString) : PpData :=
  .data false (.list [ofString "<val of unprintable type ", s, ofString ">"])

/-- Original `pp_exn_def`: the printing of an exception value. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_exn_def"]
def ppExn {α : Type} (_e : α) : PpData := ppToken (ofString "<exn>")

/-- Original `app_intersperse_def`: insert `c` between the elements of an
    `app_list` list, keeping the tree shape of the first and last elements. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "app_intersperse_def"]
def appIntersperse {α : Type} (c : α) : List (AppList α) → AppList α
  | [] => .nil
  | [x] => x
  | x :: y :: zs => .append (.append x (.list [c])) (appIntersperse c (y :: zs))

/-- Original `pp_contents_def`: the raw contents of a printing. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_contents_def"]
def ppContents : PpData → AppList MlString
  | .data _ xs => xs

/-- Original `pp_no_parens_def`: drop the parentheses flag. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_no_parens_def"]
def ppNoParens (pp : PpData) : PpData := .data false (ppContents pp)

/-- Original `app_list_wrap_def`: `l xs r` as a nested `app_list`. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "app_list_wrap_def"]
def appListWrap {α : Type} (l : α) (xs : AppList α) (r : α) : AppList α :=
  .append (.list [l]) (.append xs (.list [r]))

/-- Original `pp_paren_contents_def`: the contents, parenthesised when the flag
    is set. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_paren_contents_def"]
def ppParenContents : PpData → AppList MlString
  | .data false xs => xs
  | .data true xs => appListWrap (ofString "(") xs (ofString ")")

/-- Original `pp_paren_tuple_def`: a tuple of printings, comma separated. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_paren_tuple_def"]
def ppParenTuple (pps : List PpData) : PpData :=
  .data false
    (appListWrap (ofString "(") (appIntersperse (ofString ", ") (pps.map ppContents))
      (ofString ")"))

/-- Original `pp_spaced_block_def`: a space-separated block, parenthesised when
    it has more than one element. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_spaced_block_def"]
def ppSpacedBlock (xs : List PpData) : PpData :=
  .data (xs.length > 1) (appIntersperse (ofString " ") (xs.map ppParenContents))

/-- Original `pp_app_block_def`: an application, with the name first. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_app_block_def"]
def ppAppBlock (nm : MlString) (xs : List PpData) : PpData :=
  ppSpacedBlock (ppToken nm :: xs)

/-- Original `pp_val_eq_def`: `val nm = value : ty`. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_val_eq_def"]
def ppValEq {α : Type} (nm : MlString) (ppF : α → PpData) (v : α) (ty : MlString) :
    PpData :=
  .data false
    (.append (.list [ofString "val ", nm, ofString " = "])
      (.append (ppContents (ppF v)) (.list [ofString ": ", ty, ofString "\n"])))

/-- Original `pp_val_hidden_type_def`: a value whose type is not printable. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_val_hidden_type_def"]
def ppValHiddenType (nm ty : MlString) : PpData :=
  .data false (.list [ofString "val ", nm, ofString " <not printable> : ", ty, ofString "\n"])

/-- Original `pp_failure_message_def`: a printing failure. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_failure_message_def"]
def ppFailureMessage (s : MlString) : PpData :=
  .data false (.list [ofString "<failure: ", s, ofString ">\n"])

/-- Original `pp_list_def`: a semicolon-separated list. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_list_def"]
def ppList {α : Type} (f : α → PpData) (xs : List α) : PpData :=
  .data false
    (appListWrap (ofString "[")
      (appIntersperse (ofString "; ") (xs.map fun x => ppContents (f x)))
      (ofString "]"))

/-- Original `pp_unit_def`: the unit value. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_unit_def"]
def ppUnit {α : Type} (_u : α) : PpData := ppToken (ofString "()")

/-- Original `escape_str_app_list_def`: the quoted-string contents from index
    `i`, splitting at each escape sequence. HOL's termination measure
    `strlen s - i` is the Lean `termination_by` below; the recursive call
    advances past the found index, which `strFindi_range` keeps in range. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "escape_str_app_list_def"]
noncomputable def escapeStrAppList (s : MlString) (i : Nat) : AppList MlString :=
  match h : strFindi (fun c => (charEscapeSeq c).isSome) i s with
  | none => .list [substring s i (strlen s - i)]
  | some j =>
    .append
      (.list [substring s i (j - i),
        (match charEscapeSeq (strsub s j) with | none => .implode [] | some t => t)])
      (escapeStrAppList s (j + 1))
termination_by strlen s - i
decreasing_by
  have hr := strFindi_range (fun c => (charEscapeSeq c).isSome) i s j h
  simp_wf
  omega

/-- Original `findi_map_escape` (`mlprettyprinterScript.sml:117`, `[local]`):
    flattening the escaped characters from `i` splits at the first escape
    sequence. The Lean proof spells out the `drop`/`take`/`map`/`flatten`
    surgery that HOL's `fs`/`EVERY_CASE_TAC` discharge in one step: 33 lines
    against HOL's 11-line tactic script. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "findi_map_escape"]
theorem findiMapEscape (P : HolChar → Bool) (i : Nat) (s : MlString)
    (h : P = fun c => (charEscapeSeq c).isSome) :
    (((explode s).drop i).map charEscaped).flatten =
      match strFindi P i s with
      | none => (explode s).drop i
      | some j =>
        ((explode s).drop i).take (j - i) ++
          (match charEscapeSeq (strsub s j) with
           | none => [] | some t => explode t) ++
          (((explode s).drop (j + 1)).map charEscaped).flatten := by
  subst h
  fun_induction strFindi (fun c => (charEscapeSeq c).isSome) i s with
  | case1 x hlt hp =>
    have hlen : x < (explode s).length := by
      simpa only [strlen_eq_explode_length] using hlt
    obtain ⟨t, ht⟩ : ∃ t, charEscapeSeq (strsub s x) = some t := by
      refine Option.ne_none_iff_exists'.mp ?_
      intro hc
      simp [hc] at hp
    dsimp only
    rw [Nat.sub_self, List.take_zero, List.nil_append, List.drop_eq_getElem_cons hlen,
      List.map_cons, List.flatten_cons, charEscaped, ← holEl_eq_getElem x (explode s) hlen,
      ← strsub, ht]
  | case2 x hlt hn ih =>
    have hlen : x < (explode s).length := by
      simpa only [strlen_eq_explode_length] using hlt
    have hnone : charEscapeSeq (strsub s x) = none := by simpa using hn
    rw [List.drop_eq_getElem_cons hlen, List.map_cons, List.flatten_cons, charEscaped,
      ← holEl_eq_getElem x (explode s) hlen, ← strsub, hnone, ih]
    cases hR : strFindi (fun c => (charEscapeSeq c).isSome) (x + 1) s with
    | none =>
      dsimp only
      simp
    | some j =>
      dsimp only
      obtain ⟨hge, _⟩ :=
        strFindi_range (fun c => (charEscapeSeq c).isSome) (x + 1) s j hR
      rw [show j - x = j - (x + 1) + 1 by omega, List.take_succ_cons]
      rfl
  | case3 x hn =>
    have hge : (explode s).length ≤ x := by
      have := strlen_eq_explode_length s
      omega
    dsimp only
    rw [List.drop_eq_nil_of_le hge, List.map_nil, List.flatten_nil]

/-- `substring` with a length that reaches the end of the string is the
    remaining characters. Proved here because the ported `substring_def`
    clamps through the same `if` chain as HOL. -/
private theorem substring_self_take (s : MlString) (i : Nat) :
    substring s i (strlen s - i) = .implode ((explode s).drop i) := by
  rw [substring]
  by_cases h : i ≤ strlen s
  · rw [ite_eq_left (by omega)]
    congr 1
    rw [strlen_eq_explode_length, ← List.length_drop, List.take_length]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have hle : (explode s).length ≤ i := by
      have := strlen_eq_explode_length s
      omega
    rw [List.drop_eq_nil_of_le hle]

/-- `substring` in range is the clamped `take` of the remaining characters. -/
private theorem substring_take (s : MlString) (i len : Nat) (h : i + len ≤ strlen s) :
    substring s i len = .implode (((explode s).drop i).take len) := by
  rw [substring, ite_eq_left h]

/-- Original `escape_str_app_list_thm`: concatenating the escaped-character
    tree from `i` gives the escaped characters from `i`. The proof follows
    HOL's `recInduct`/`EVERY_CASE_TAC` script through `findiMapEscape`; it is
    27 lines against HOL's 11-line tactic script. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "escape_str_app_list_thm"]
theorem escapeStrAppList_thm (i : Nat) (s : MlString) :
    concat (appListAppend (escapeStrAppList s i)) =
      .implode (((explode s).drop i).map charEscaped |>.flatten) := by
  fun_induction escapeStrAppList s i with
  | case1 x h =>
    simp only [appListAppend, appendAux, List.append_nil, concat_sing]
    rw [findiMapEscape (fun c => (charEscapeSeq c).isSome) x s rfl]
    simp only [h]
    exact substring_self_take s x
  | case2 x j h ih =>
    have hsub : substring s x (j - x) = .implode (((explode s).drop x).take (j - x)) := by
      have hr := strFindi_range (fun c => (charEscapeSeq c).isSome) x s j h
      exact substring_take s x (j - x) (by omega)
    have hesc : (match charEscapeSeq (strsub s j) with
          | none => MlString.implode [] | some t => t)
        = MlString.implode (match charEscapeSeq (strsub s j) with
            | none => [] | some t => explode t) := by
      cases hc : charEscapeSeq (strsub s j) with
      | none => rfl
      | some t => simp
    rw [(appListAppend_thm_sameType (.list [substring s x (j - x),
        match charEscapeSeq (strsub s j) with | none => .implode [] | some t => t])
        (escapeStrAppList s (j + 1)) []).1]
    rw [concat_append]
    rw [ih]
    simp only [appListAppend, appendAux, List.append_nil]
    rw [concat_cons, concat_sing, hsub, hesc]
    rw [findiMapEscape (fun c => (charEscapeSeq c).isSome) x s rfl]
    simp only [h]
    rw [← implode_append, ← implode_append]

/-- Flattening a wrapped `app_list` is the left element, the flattening of the
    wrapped tree and the right element. -/
private theorem appListAppend_wrap {α : Type} (l : α) (xs : AppList α) (r : α) :
    appListAppend (appListWrap l xs r) = [l] ++ (appListAppend xs ++ [r]) := by
  simp only [appListWrap, appListAppend, appendAux, List.append_nil]
  rw [appendAux_thm xs [r]]

/-- Flattening a `List` node is its element list. -/
private theorem appListAppend_list {α : Type} (xs : List α) :
    appListAppend (.list xs) = xs := by
  simp [appListAppend, appendAux]

/-- Original `pp_string_def`: a quoted string with its characters escaped. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_string_def"]
noncomputable def ppString (s : MlString) : PpData :=
  .data false (appListWrap (ofString "\"") (escapeStrAppList s 0) (ofString "\""))

/-- Original `pp_string_thm`: the printing concatenates to the escaped string. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_string_thm"]
theorem ppString_thm (s : MlString) :
    concat (appListAppend (ppContents (ppString s))) = escapeStr s := by
  rw [ppString, ppContents, appListAppend_wrap]
  rw [concat_append, concat_append, concat_cons, concat_nil]
  rw [escapeStrAppList_thm, List.drop_zero]
  simp only [strcat_nil, escapeStr, implode_append, strcat_assoc, implode_explode]

/-- Original `pp_bool_def`: the two Boolean constants. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_bool_def"]
def ppBool (b : Bool) : PpData :=
  .data false (.list [if b then ofString "True" else ofString "False"])

/-- Original `pp_app_list_def`: print an `app_list` as a constructor
    application. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_app_list_def"]
noncomputable def ppAppList {α : Type} (f : α → PpData) : AppList α → PpData
  | .list xs => ppAppBlock (ofString "List") [ppList f xs]
  | .nil => ppToken (ofString "Nil")
  | .append x y => ppAppBlock (ofString "Append") [ppAppList f x, ppAppList f y]

/-- Original `pp_pp_data_def`: print a `pp_data` value itself. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_pp_data_def"]
noncomputable def ppPpData : PpData → PpData
  | .data b d => ppAppBlock (ofString "PP_Data") [ppBool b, ppAppList ppString d]

/-- Original `pp_char_def`: a quoted character with its escape sequence. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_char_def"]
noncomputable def ppChar (c : HolChar) : PpData :=
  .data false (.list [ofString "#\"",
    (match charEscapeSeq c with | none => MlString.implode [c] | some t => t), ofString "\""])

/-- Original `pp_char_thm`: the printing concatenates to the escaped character. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_char_thm"]
theorem ppChar_thm (c : HolChar) :
    concat (appListAppend (ppContents (ppChar c))) = escapeChar c := by
  have hesc : (match charEscapeSeq c with
        | none => MlString.implode [c] | some t => t) = .implode (charEscaped c) := by
    cases hc : charEscapeSeq c with
    | none => simp [charEscaped, hc]
    | some t => simp [charEscaped, hc]
  rw [ppChar, ppContents, appListAppend_list, concat_cons, concat_cons, concat_sing]
  simp only [escapeChar, implode_append, strcat_assoc, hesc, implode_explode]

/-- Original `pp_int_def`: the CakeML integer rendering. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_int_def"]
def ppInt (i : Int) : PpData := ppToken (MlInt.holToString i)

/-- Original `pp_word8_def`: an 8-bit word as `Word8.fromInt`. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_word8_def"]
def ppWord8 (w : BitVec 8) : PpData :=
  ppAppBlock (ofString "Word8.fromInt") [ppInt (BitVec.toInt w)]

/-- Original `pp_word64_def`: a 64-bit word as `Word64.fromInt`. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_word64_def"]
def ppWord64 (w : BitVec 64) : PpData :=
  ppAppBlock (ofString "Word64.fromInt") [ppInt (BitVec.toInt w)]

/-- Original `pp_array_def`: arrays are not printable. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_array_def"]
def ppArray {α β : Type} (_f : α) (_arr : β) : PpData := ppToken (ofString "<array>")

/-- Original `pp_ref_def`: references are not printable. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_ref_def"]
def ppRef {α β : Type} (_f : α) (_r : β) : PpData := ppToken (ofString "<ref>")

/-- Original `pp_word8array_def`: word-8 arrays are not printable. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_word8array_def"]
def ppWord8Array {α : Type} (_arr : α) : PpData := ppToken (ofString "<w8array>")

/-- Original `pp_vector_def`: a vector as `Vector.fromList` of its elements.
    The instance renders `mlvector$toList`'s total `EL`; it is inherited from
    the tagged `toList` (`inherited_from`). -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_vector_def"
  (total_function_inhabitants := [α])]
noncomputable def ppVector {α : Type} [Nonempty α] (f : α → PpData) (v : HolVector α) :
    PpData :=
  ppAppBlock (ofString "Vector.fromList") [ppList f (toList v)]

/-- Original `pp_default_type_def`: the monomorphisation placeholder. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "pp_default_type_def"]
def ppDefaultType (_v : DefaultType) : PpData :=
  ppToken (ofString "<val of default type: this should be impossible>")

/-- Original `fromRat_def`: a rational as `n` or `n/d`. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "fromRat_def"]
def fromRat (n : Int) (d : Nat) : AppList MlString :=
  if d = 1 then .list [MlInt.holToString n]
  else .list [MlInt.holToString n, ofString "/", MlInt.holToString (Int.ofNat d)]

/-- Original `fromOption_def`: `NONE` or `SOME x` with `f` applied to `x`. -/
@[hol "cakeml/basis/pure/mlprettyprinterScript.sml" "fromOption_def"]
def fromOption {α : Type} (f : α → AppList MlString) (opt : Option α) :
    AppList MlString :=
  match opt with
  | none => .list [ofString "NONE"]
  | some x => .append (.list [ofString "SOME "]) (f x)

end Flapjack.Basis.Pure.MlPrettyprinter
