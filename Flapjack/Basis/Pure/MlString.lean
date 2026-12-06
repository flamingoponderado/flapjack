module

public import Flapjack.HolRef

@[expose] public section

/-!
# Faithful Cake `mlstring` carrier

Lean counterpart of `cakeml/basis/pure/mlstringScript.sml`:

```
Datatype:
  mlstring = implode string
End
```

HOL `string` is `char list`, and HOL `char` is the canonical 256-element type
(`HOL/src/string/stringScript.sml` defines it through the bijection
`CHR : num -> char`, `ORD : char -> num`).  `HolChar` models HOL `char` by
`BitVec 8`, the canonical 256-element carrier, exactly as HOL `word` types are
modeled by `BitVec width` throughout Flapjack.  The single constructor `implode`
of `MlString` is then exactly HOL's `mlstring = implode string`, so the datatype
is shape-exact and carries no word-width or typeclass side condition.

This is the carrier needed to make the `stackLang`/`stack_names` program
theorems exact, since HOL `stackLang$prog` is polymorphic in a single word type
and its FFI constructor stores an `mlstring`, whereas the executable
`Flapjack.Compiler.Backend.StackCarrier.ProgW` uses Lean `String`.
-/

namespace Flapjack.Basis.Pure.MlString

/-- Model of HOL `char`: the canonical 256-element type.  HOL `char` is an
abstract type with a bijection `CHR`/`ORD` to the 256 values; `BitVec 8` has the
same cardinality and exposes the same data, matching the repo convention of
modeling HOL word types with `BitVec`. -/
abbrev HolChar := BitVec 8

/-- Exact port of HOL `isLower` (`HOL/src/string/stringScript.sml:78`): the
    character code lies between `#"a"` and `#"z"`. -/
@[hol "HOL/src/string/stringScript.sml" "isLower_def"]
def isLowerChar (c : HolChar) : Bool := 97 ≤ c.toNat && c.toNat ≤ 122

/-- Exact port of HOL `isUpper` (`HOL/src/string/stringScript.sml:82`): the
    character code lies between `#"A"` and `#"Z"`. -/
@[hol "HOL/src/string/stringScript.sml" "isUpper_def"]
def isUpperChar (c : HolChar) : Bool := 65 ≤ c.toNat && c.toNat ≤ 90

/-- Exact port of HOL `isAlpha` (`HOL/src/string/stringScript.sml:86`). -/
@[hol "HOL/src/string/stringScript.sml" "isAlpha_def"]
def isAlphaChar (c : HolChar) : Bool := isLowerChar c || isUpperChar c

/-- Exact port of HOL `isDigit` (`HOL/src/string/stringScript.sml:82`): the
    character code lies between `#"0"` and `#"9"`. -/
@[hol "HOL/src/string/stringScript.sml" "isDigit_def"]
def holIsDigit (c : HolChar) : Bool := 48 ≤ c.toNat && c.toNat ≤ 57

/-- Exact port of HOL `isHexDigit` (`HOL/src/string/stringScript.sml:89`): a
    decimal digit, a lowercase hex letter `a`..`f`, or `A`..`F`. -/
@[hol "HOL/src/string/stringScript.sml" "isHexDigit_def"]
def holIsHexDigit (c : HolChar) : Bool :=
  (48 ≤ c.toNat && c.toNat ≤ 57) || (97 ≤ c.toNat && c.toNat ≤ 102) ||
    (65 ≤ c.toNat && c.toNat ≤ 70)

/-- Exact port of HOL `isAlphaNum` (`HOL/src/string/stringScript.sml:95`). -/
@[hol "HOL/src/string/stringScript.sml" "isAlphaNum_def"]
def holIsAlphaNum (c : HolChar) : Bool := isAlphaChar c || holIsDigit c

/-- Exact port of HOL `isSpace` (`HOL/src/string/stringScript.sml:117`): the
    space character or one of the control codes 9..13. -/
@[hol "HOL/src/string/stringScript.sml" "isSpace_def"]
def holIsSpace (c : HolChar) : Bool := c.toNat = 32 || (9 ≤ c.toNat && c.toNat ≤ 13)

/-- Exact port of HOL `isPrint` (`HOL/src/string/stringScript.sml`): the
    character code lies between `#" "` and 126. -/
@[hol "HOL/src/string/stringScript.sml" "isPrint_def"]
def holIsPrint (c : HolChar) : Bool := 32 ≤ c.toNat && c.toNat < 127

/-- Exact port of HOL `isGraph`: printable and not whitespace. -/
@[hol "HOL/src/string/stringScript.sml" "isGraph_def"]
def holIsGraph (c : HolChar) : Bool := holIsPrint c && !holIsSpace c

/-- Exact port of HOL `isPunct`: graphic and not alphanumeric. -/
@[hol "HOL/src/string/stringScript.sml" "isPunct_def"]
def holIsPunct (c : HolChar) : Bool := holIsGraph c && !holIsAlphaNum c

/-- Exact port of HOL `isAscii`: the character code is at most 127. -/
@[hol "HOL/src/string/stringScript.sml" "isAscii_def"]
def holIsAscii (c : HolChar) : Bool := c.toNat ≤ 127

/-- Exact port of HOL `isCntrl`: below `#" "` or at least 127. -/
@[hol "HOL/src/string/stringScript.sml" "isCntrl_def"]
def holIsCntrl (c : HolChar) : Bool := c.toNat < 32 || 127 ≤ c.toNat

/-- Original `isAlphaNum_isPrint`: an alphanumeric character is printable. -/
@[hol "HOL/src/string/stringScript.sml" "isAlphaNum_isPrint"]
theorem isAlphaNum_isPrint (x : HolChar) :
    holIsAlphaNum x = true → holIsPrint x = true := by
  rw [holIsAlphaNum, holIsPrint, isAlphaChar, isLowerChar, isUpperChar, holIsDigit]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro ((h | h) | h)
  all_goals omega

/-- Original `isHexDigit_isAlphaNum`: a hexadecimal digit is alphanumeric. -/
@[hol "HOL/src/string/stringScript.sml" "isHexDigit_isAlphaNum"]
theorem isHexDigit_isAlphaNum (x : HolChar) :
    holIsHexDigit x = true → holIsAlphaNum x = true := by
  rw [holIsHexDigit, holIsAlphaNum, isAlphaChar, isLowerChar, isUpperChar, holIsDigit]
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  rintro ((h | h) | h)
  all_goals omega

/-- Original `isHexDigit_isPrint`: a hexadecimal digit is printable. -/
@[hol "HOL/src/string/stringScript.sml" "isHexDigit_isPrint"]
theorem isHexDigit_isPrint (x : HolChar) :
    holIsHexDigit x = true → holIsPrint x = true := by
  intro h
  exact isAlphaNum_isPrint x (isHexDigit_isAlphaNum x h)

/-- Exact port of HOL `Datatype: mlstring = implode string`
    (`cakeml/basis/pure/mlstringScript.sml:19-21`).

    `string` is `char list`; with `HolChar = BitVec 8` the field is
    `List (BitVec 8)`.  Single-constructor datatype with no side condition. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "mlstring"]
inductive MlString where
  | implode (data : List HolChar)
  deriving Repr, DecidableEq, Inhabited

namespace MlString

/-- HOL `explode`: the underlying character list.  Structural accessor matching
    `mlstringScript.sml:70-72` (`explode s = explode_aux s 0 (strlen s)`, with
    `explode (strlit ls) = ls`).  Untagged infrastructure. -/
def explode : MlString → List HolChar
  | .implode data => data

/-- Original `explode_implode`: exploding a constructor returns its argument. -/
@[simp, hol "cakeml/basis/pure/mlstringScript.sml" "explode_implode"]
theorem explode_implode (data : List HolChar) :
    explode (.implode data) = data := rfl

/-- Original `implode_explode`: rebuilding a string from its characters is the
string itself. -/
@[simp, hol "cakeml/basis/pure/mlstringScript.sml" "implode_explode"]
theorem implode_explode (s : MlString) : MlString.implode (explode s) = s := by
  cases s
  rfl

/-- Exact HOL `concat_def`: `concat l = strlit (FLAT (MAP (λs. case s of
strlit x => x) l))`; `strlit` is the constructor (now `implode`) and the case
expression is `explode`. -/
@[hol "cakeml/basis/pure/mlstringScript.sml" "concat_def"]
def concat (l : List MlString) : MlString :=
  .implode (l.map fun s => match s with | .implode x => x).flatten

end MlString



/-- Kernel-checked byte codec between the executable Lean `String` and the
faithful HOL `mlstring = implode string`.

HOL `strlit` of a `char list` corresponds to `MlString.implode` of the same
character codes; the executable Flapjack `stackLang`/`stack_names` program
carrier stores FFI names as Lean `String`.  `ofString` encodes a Lean string by
the low byte of each character code (`BitVec.ofNat 8` truncates modulo 256,
exactly HOL `ORD`/`CHR` on 8-bit characters) and `toStringOfBytes` decodes the
bytes back.  Both are Flapjack-specific infrastructure (no single HOL
counterpart), so they stay untagged.

`toStringOfBytes_ofString_of_bytes` recovers a Lean string exactly when every
character code is < 256, i.e. on the byte range HOL `char` can represent;
`ofString_toStringOfBytes` is total on `MlString`.  These give the checked
relationship needed to relate a production `String` FFI field to the exact
`mlstring` carrier (bead `flapjack-pxn.18.5.15.3.11.2.3`). -/
def ofString (s : String) : MlString :=
  .implode (s.toList.map (fun c => BitVec.ofNat 8 c.toNat))

/-- Decode an `MlString` to a Lean `String` by reading each byte as a character
code.  See `ofString`. -/
def toStringOfBytes (m : MlString) : String :=
  String.ofList (m.explode.map (fun b => Char.ofNat b.toNat))

@[simp] theorem explode_ofString (s : String) :
    (ofString s).explode = s.toList.map (fun c => BitVec.ofNat 8 c.toNat) := rfl

/-- `Char.ofNat` preserves byte-ranged codes. -/
theorem ofNat_toNat_char (b : BitVec 8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have hvalid : b.toNat.isValidChar := by
    simp only [Nat.isValidChar]
    left
    have := b.isLt
    omega
  rw [Char.ofNat, dif_pos hvalid]
  unfold Char.ofNatAux
  simp

/-- Encoding a byte-ranged character code is exact. -/
theorem char_of_byte_toNat (c : Char) (h : c.toNat < 256) :
    (BitVec.ofNat 8 c.toNat).toNat = c.toNat := by
  rw [BitVec.toNat_ofNat]
  change c.toNat % 256 = c.toNat
  exact Nat.mod_eq_of_lt h

/-- The low-byte projection of `ofString` is explicit: decoding `ofString s`
recovers each character code modulo 256.  For an arbitrary Lean `String`
(characters outside the byte range) `ofString` truncates the code to its low
byte, so `toStringOfBytes (ofString s) = s` holds only on the byte range — see
`ofString_char_toNat_mod` and `toStringOfBytes_ofString_of_bytes`. -/
@[simp] theorem explode_map_toNat_ofString (s : String) :
    (ofString s).explode.map BitVec.toNat =
      s.toList.map (fun c => c.toNat % 256) := by
  rw [explode_ofString, List.map_map]
  apply List.map_congr_left
  intro c _
  show BitVec.toNat (BitVec.ofNat 8 c.toNat) = c.toNat % 256
  rw [BitVec.toNat_ofNat]

/-- Character codes outside the byte range are explicitly truncated to their low
byte by `ofString`; this records the non-byte behavior rather than implying a
silent identity on arbitrary Lean strings. -/
theorem ofString_char_toNat_mod (c : Char) :
    (BitVec.ofNat 8 c.toNat).toNat = c.toNat % 256 := by
  rw [BitVec.toNat_ofNat]

/-- `MlString -> String -> MlString` round trips exactly. -/
theorem ofString_toStringOfBytes (m : MlString) :
    ofString (toStringOfBytes m) = m := by
  cases m with
  | implode data =>
    unfold toStringOfBytes ofString
    simp only [MlString.explode_implode, String.toList_ofList, List.map_map]
    congr 1
    simpa only [List.map_id] using
      List.map_congr_left (l := data) (g := id)
        (fun b _ => by
          rw [Function.comp_apply, ofNat_toNat_char, id_eq]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          change b.toNat % 256 = b.toNat
          exact Nat.mod_eq_of_lt (by have := b.isLt; simpa using this))

/-- `String -> MlString -> String` recovers the original string exactly when
every character code is < 256 (the range HOL `char` represents). -/
theorem toStringOfBytes_ofString_of_bytes (s : String)
    (h : ∀ c ∈ s.toList, c.toNat < 256) :
    toStringOfBytes (ofString s) = s := by
  apply String.toList_inj.mp
  unfold toStringOfBytes ofString
  rw [String.toList_ofList, MlString.explode_implode, List.map_map]
  simpa only [List.map_id] using
    List.map_congr_left (l := s.toList) (g := id)
      (fun c hc => by
        rw [Function.comp_apply, char_of_byte_toNat c (h c hc)]
        simp [Char.ofNat_toNat])

end Flapjack.Basis.Pure.MlString
