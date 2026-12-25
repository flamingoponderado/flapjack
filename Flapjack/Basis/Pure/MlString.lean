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

/-- Exact port of HOL `toLower` (`HOL/src/string/stringScript.sml`): an
    uppercase character is shifted down by 32. HOL's `CHR` is rendered by
    `BitVec.ofNat 8`; for an uppercase `c` the argument `ORD c + 32` is at most
    122, so it is always below 256, where this agrees with HOL's `CHR`. -/
@[hol "HOL/src/string/stringScript.sml" "toLower_def"]
def holToLower (c : HolChar) : HolChar :=
  if isUpperChar c then BitVec.ofNat 8 (c.toNat + 32) else c

/-- Exact port of HOL `toUpper`: a lowercase character is shifted up by 32.
    For a lowercase `c` the argument `ORD c - 32` is at least 65, so it is
    below 256 and the `BitVec.ofNat 8` rendering agrees with HOL's `CHR`. -/
@[hol "HOL/src/string/stringScript.sml" "toUpper_def"]
def holToUpper (c : HolChar) : HolChar :=
  if isLowerChar c then BitVec.ofNat 8 (c.toNat - 32) else c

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

/-! ## The `CHR`/`ORD` bijection

HOL's `char` is the 256-element type with the bijection `CHR : num -> char` and
`ORD : char -> num` (`HOL/src/string/stringScript.sml:20-50`). `HolChar` is
`BitVec 8`, so `ORD` is `BitVec.toNat` and `CHR` is rendered by
`BitVec.ofNat 8`, the same carrier as everywhere else in Flapjack. Every
ported statement keeps HOL's `n < 256` side condition, which is exactly the
range where `BitVec.ofNat 8` agrees with HOL's `CHR`; HOL's value outside that
range is `ARB` and no ported statement uses it. -/

/-- `CHR r` for `r < 256` is the character with code `r`. -/
private theorem holChr_toNat_of_lt (r : Nat) (hr : r < 256) :
    (BitVec.ofNat 8 r).toNat = r := by
  rw [BitVec.toNat_ofNat]
  have h256 : (2 : Nat) ^ 8 = 256 := by decide
  rw [h256, Nat.mod_eq_of_lt hr]

/-- Original `ORD_11`: `ORD` is injective. -/
@[hol "HOL/src/string/stringScript.sml" "ORD_11"]
theorem holOrd_11 (a a' : HolChar) : a.toNat = a'.toNat ↔ a = a' :=
  BitVec.toNat_inj

/-- Original `CHR_11`: `CHR` is injective on the 256 characters; both premises
    are retained. -/
@[hol "HOL/src/string/stringScript.sml" "CHR_11"]
theorem holChr_11 (r r' : Nat) (hr : r < 256) (hr' : r' < 256) :
    (BitVec.ofNat 8 r = BitVec.ofNat 8 r' ↔ r = r') := by
  rw [← BitVec.toNat_inj, holChr_toNat_of_lt r hr, holChr_toNat_of_lt r' hr']

/-- Original `ORD_ONTO`: every `r < 256` is the code of some character. -/
@[hol "HOL/src/string/stringScript.sml" "ORD_ONTO"]
theorem holOrd_onto (r : Nat) : r < 256 ↔ ∃ a : HolChar, r = a.toNat := by
  constructor
  · intro hr
    exact ⟨BitVec.ofNat 8 r, (holChr_toNat_of_lt r hr).symm⟩
  · rintro ⟨a, rfl⟩
    have h := BitVec.isLt a
    have h256 : (2 : Nat) ^ 8 = 256 := by decide
    rw [h256] at h
    exact h

/-- Original `CHR_ONTO`: every character is `CHR` of a code below 256. -/
@[hol "HOL/src/string/stringScript.sml" "CHR_ONTO"]
theorem holChr_onto (a : HolChar) :
    ∃ r : Nat, a = BitVec.ofNat 8 r ∧ r < 256 := by
  refine ⟨a.toNat, ?_, ?_⟩
  · simp
  · have h := BitVec.isLt a
    have h256 : (2 : Nat) ^ 8 = 256 := by decide
    rw [h256] at h
    exact h

/-- Original `CHR_ORD`: `CHR (ORD a) = a`. -/
@[hol "HOL/src/string/stringScript.sml" "CHR_ORD"]
theorem holChr_ord (a : HolChar) : BitVec.ofNat 8 a.toNat = a := by simp

/-- Original `ORD_CHR`: `r < 256` iff `ORD (CHR r) = r`. -/
@[hol "HOL/src/string/stringScript.sml" "ORD_CHR"]
theorem holOrd_chr (r : Nat) : r < 256 ↔ (BitVec.ofNat 8 r).toNat = r := by
  constructor
  · intro hr
    exact holChr_toNat_of_lt r hr
  · intro h
    have hlt := BitVec.isLt (BitVec.ofNat 8 r)
    rw [h] at hlt
    have h256 : (2 : Nat) ^ 8 = 256 := by decide
    rw [h256] at hlt
    exact hlt

/-- Original `ORD_CHR_RWT`: `ORD (CHR r) = r` for `r < 256`. -/
@[hol "HOL/src/string/stringScript.sml" "ORD_CHR_RWT"]
theorem holOrd_chr_rwt (r : Nat) (hr : r < 256) :
    (BitVec.ofNat 8 r).toNat = r :=
  holChr_toNat_of_lt r hr

/-- Original `ORD_BOUND`: every character code is below 256. -/
@[hol "HOL/src/string/stringScript.sml" "ORD_BOUND"]
theorem holOrd_bound (c : HolChar) : c.toNat < 256 := by
  have h := BitVec.isLt c
  have h256 : (2 : Nat) ^ 8 = 256 := by decide
  rw [h256] at h
  exact h

/-- Original `CHAR_EQ_THM`: character equality is code equality. -/
@[hol "HOL/src/string/stringScript.sml" "CHAR_EQ_THM"]
theorem holChar_eq_thm (c1 c2 : HolChar) :
    (c1 = c2) ↔ c1.toNat = c2.toNat :=
  BitVec.toNat_inj.symm

/-- Original `char_nchotomy`: every character is `CHR` of some number. -/
@[hol "HOL/src/string/stringScript.sml" "char_nchotomy"]
theorem holChar_nchotomy (c : HolChar) : ∃ n : Nat, c = BitVec.ofNat 8 n :=
  ⟨c.toNat, (holChr_ord c).symm⟩

/-- Original `ranged_char_nchotomy`: every character is `CHR` of a number
    below 256. -/
@[hol "HOL/src/string/stringScript.sml" "ranged_char_nchotomy"]
theorem holRangedChar_nchotomy (c : HolChar) :
    ∃ n : Nat, c = BitVec.ofNat 8 n ∧ n < 256 :=
  ⟨c.toNat, (holChr_ord c).symm, holOrd_bound c⟩

/-- Original `RC_char_lt`: the reflexive closure of the character order is its
    non-strict order. HOL's `RC R` is `\x y. x = y \/ R x y`, and `char_lt`
    and `char_le` are the `BitVec 8` order and its non-strict version, so the
    Lean statement is the pointwise function equality. -/
@[hol "HOL/src/string/stringScript.sml" "RC_char_lt"]
theorem holRC_char_lt :
    (fun a b : HolChar => a = b ∨ a < b) = fun a b : HolChar => a ≤ b := by
  funext a b
  apply propext
  have h1 : a < b ↔ a.toNat < b.toNat := BitVec.lt_def
  have h2 : a ≤ b ↔ a.toNat ≤ b.toNat := BitVec.le_def
  have h3 : a = b ↔ a.toNat = b.toNat := (holOrd_11 a b).symm
  rw [h1, h2, h3]
  constructor
  · rintro (h | h)
    · omega
    · omega
  · intro h
    omega

/-- Original `WF_char_lt`: the character order is well founded. It is
    transferred from the well-founded order on `num` along `ORD`, i.e.
    `BitVec.toNat`. -/
@[hol "HOL/src/string/stringScript.sml" "WF_char_lt"]
theorem holWF_char_lt : WellFounded (fun a b : HolChar => a < b) := by
  have h : (fun a b : HolChar => a < b) = (fun a b => a.toNat < b.toNat) := by
    funext a b
    exact propext BitVec.lt_def
  rw [h]
  exact InvImage.wf BitVec.toNat Nat.lt_wfRel.wf

/-- Original `CHAR_INDUCT_THM`: it suffices to prove a Boolean property for
    `CHR n` for every `n < 256`. HOL's `P` is `char -> bool`, so the Lean
    statement keeps `P : HolChar → Bool` and renders `P x` as `P x = true`. -/
@[hol "HOL/src/string/stringScript.sml" "CHAR_INDUCT_THM"]
theorem holChar_induct (P : HolChar → Bool)
    (hchr : ∀ n : Nat, n < 256 → P (BitVec.ofNat 8 n) = true) (c : HolChar) :
    P c = true := by
  have hc : BitVec.ofNat 8 c.toNat = c := holChr_ord c
  rw [← hc]
  exact hchr c.toNat (holOrd_bound c)

/-- Original `STRCAT_EQ_EMPTY`: a concatenation of strings is empty exactly
    when both parts are. HOL's `string` is `char list`, so `STRCAT` is `++`
    and `""` is `[]`. -/
@[hol "HOL/src/string/stringScript.sml" "STRCAT_EQ_EMPTY"]
theorem holStrcat_eq_empty (l1 l2 : List HolChar) :
    l1 ++ l2 = [] ↔ l1 = [] ∧ l2 = [] :=
  List.append_eq_nil_iff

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
  rw [Char.ofNat, dite_eq_left hvalid]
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
