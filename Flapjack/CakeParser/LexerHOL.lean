module

public import Flapjack.CakeParser.Lexer
public import Flapjack.Misc.ASCIInumbers
public import Flapjack.Misc.ListEl

@[expose] public section

/-!
# Faithful `lexer_fun` port

Counterparts of the structural-recursion declarations in
`cakeml/semantics/lexer_funScript.sml`: `mkCharS_def`, `read_while_def` and
`read_while_thm`, `is_single_char_symbol_def`, `isSymbol_def`,
`read_char_as_3digits_def` and `read_char_as_3digits_reduces`,
`read_string_def`/`read_string_thm`, `skip_comment_def`/`skip_comment_thm`,
`read_FFIcall_def`/`read_FFIcall_reduces_input`,
`read_REPLcommand_def`/`read_REPLcommand_reduces_input`,
`isAlphaNumPrime_def`, `read_Ident_ret_def`, `read_Ident_def` and
`next_sym_def`.

HOL's `string` is `char list`, so every string-valued argument and result is a
`List HolChar` here (`HolChar = BitVec 8` is the reviewed `char` rendering),
exactly as in `Flapjack/CakeParser/Lexer.lean`.  HOL's total `HD` is the
reviewed `holHd`; the character predicates are the tagged `holIsDigit`,
`holIsHexDigit`, `holIsAlphaNum` and `holIsSpace` from
`Flapjack/Basis/Pure/MlString.lean`, with `isAlpha` as `isAlphaChar`.

The executable fuel-based `nextSymbolFuel`/`lexFuel` in
`Flapjack/CakeParser/Lexer.lean` stay as the compiler's observation layer; this
module carries the faithful HOL-shaped recursion.
-/

namespace Flapjack.CakeParser.LexerHOL

open Flapjack.Basis.Pure.MlString
open Flapjack.Misc.Location
open Flapjack.CakeParser.Lexer

/-- HOL `mkCharS_def` (`lexer_funScript.sml:27`): a one-character string
    literal becomes a `CharS`; every other symbol is an error. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "mkCharS_def"]
noncomputable def mkCharS : Symbol → Symbol
  | .stringS s => if s.length = 1 then .charS (holHd s) else .errorS
  | _ => .errorS

/-- HOL `read_while_def` (`lexer_funScript.sml:33`): collect the longest
    prefix of the input satisfying `P`, prepending onto the accumulator `s` and
    returning the reversed accumulator with the unconsumed rest. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_while_def"]
def readWhile (P : HolChar → Bool) : List HolChar → List HolChar →
    List HolChar × List HolChar
  | [], s => (s.reverse, [])
  | c :: cs, s => if P c then readWhile P cs (c :: s) else (s.reverse, c :: cs)

/-- HOL `read_while_thm` (`lexer_funScript.sml:41`): `read_while` never
    consumes more characters than it was given. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_while_thm"]
theorem readWhile_thm (P : HolChar → Bool) (cs s : List HolChar)
    (cs' s' : List HolChar) (h : readWhile P cs s = (s', cs')) :
    cs'.length ≤ cs.length := by
  induction cs generalizing s cs' s' with
  | nil =>
    simp only [readWhile] at h
    have hcs : cs' = [] := by
      simpa using congrArg Prod.snd h.symm
    simp [hcs]
  | cons c cs ih =>
    cases hP : P c with
    | true =>
      simp only [readWhile, hP] at h
      have := ih (c :: s) cs' s' h
      simp at this ⊢
      omega
    | false =>
      simp only [readWhile, hP] at h
      obtain ⟨_, rfl⟩ := h
      simp

/-- HOL `is_single_char_symbol_def` (`lexer_funScript.sml:51`): the single
    character delimiters. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "is_single_char_symbol_def"]
def isSingleCharSymbol (c : HolChar) : Bool :=
  (ofString "()[]{},;").explode.contains c

/-- HOL `isSymbol_def` (`lexer_funScript.sml:55`): the symbolic characters, a
    backquote followed by the punctuation set. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "isSymbol_def"]
def isSymbolChar (c : HolChar) : Bool :=
  (ofString "`!%&$#+-/:<=>?@\\~^|*").explode.contains c

/-- The decimal value of three digit characters, as HOL's `FOLDL` over the
    taken prefix in `read_char_as_3digits_def`; `none` as soon as a character
    is not a decimal digit. -/
def threeDigitsValue (ds : List HolChar) : Option Nat :=
  ds.foldl (fun (a : Option Nat) (d : HolChar) =>
      match a with
      | none => none
      | some a0 => if holIsDigit d then some (10 * a0 + (d.toNat - 48)) else none)
    (some 0)

/-- HOL `read_char_as_3digits_def` (`lexer_funScript.sml:65`): read three
    decimal digits as a character code below 256, returning the character and
    the remaining input.  HOL's `let ds = TAKE 3 str; rest = DROP 3 str in` is
    inlined here; the `FOLDL` is the helper `threeDigitsValue`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_char_as_3digits_def"]
def readCharAs3Digits (str : List HolChar) : Option (HolChar × List HolChar) :=
  if (str.take 3).length < 3 then none
  else
    match threeDigitsValue (str.take 3) with
    | none => none
    | some ci => if ci < 256 then some (BitVec.ofNat 8 ci, str.drop 3) else none

/-- HOL `read_char_as_3digits_reduces` (`lexer_funScript.sml:88`): on success
    exactly three characters are consumed. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_char_as_3digits_reduces"]
theorem readCharAs3Digits_reduces (str0 : List HolChar) (c : HolChar)
    (str : List HolChar) (h : readCharAs3Digits str0 = some (c, str)) :
    str0.length = str.length + 3 := by
  unfold readCharAs3Digits at h
  by_cases hsmall : (str0.take 3).length < 3
  · simp only [hsmall, ite_true] at h
    exact absurd h (by simp)
  · simp only [hsmall, ite_false] at h
    cases hv : threeDigitsValue (str0.take 3) with
    | none =>
      simp only [hv] at h
      exact absurd h (by simp)
    | some ci =>
      simp only [hv] at h
      by_cases hlt : ci < 256
      · simp only [hlt, ite_true] at h
        have hpair : (BitVec.ofNat 8 ci, str0.drop 3) = (c, str) := Option.some.inj h
        obtain ⟨_, hstr⟩ := (Prod.mk.injEq ..).mp hpair
        rw [← hstr]
        have hmin : (str0.take 3).length = min 3 str0.length := List.length_take ..
        have hge : 3 ≤ str0.length := by omega
        have hdrop : (str0.drop 3).length = str0.length - 3 := List.length_drop ..
        omega
      · simp only [hlt, ite_false] at h
        exact absurd h (by simp)

/-- The character produced by a backslash escape: `\\`, `\"`, and `\a`..`\r`;
    `none` for any other character following a backslash. -/
def escapeValue (x : HolChar) : Option HolChar :=
  match x.toNat with
  | 92 => some (BitVec.ofNat 8 92)
  | 34 => some (BitVec.ofNat 8 34)
  | 97 => some (BitVec.ofNat 8 7)
  | 98 => some (BitVec.ofNat 8 8)
  | 116 => some (BitVec.ofNat 8 9)
  | 110 => some (BitVec.ofNat 8 10)
  | 118 => some (BitVec.ofNat 8 11)
  | 102 => some (BitVec.ofNat 8 12)
  | 114 => some (BitVec.ofNat 8 13)
  | _ => none

/-- HOL `read_string_def` (`lexer_funScript.sml:98`): read a string literal
    body up to the closing quote, translating the backslash escapes `\\`, `\"`,
    `\a`..`\r` and three-digit decimal character codes.  `str` is the input after
    the opening quote, `s` the accumulated characters and `loc` the position.
    The nine escape clauses are the helper `escapeValue`; HOL's
    `case read_char_as_3digits (c::cs) of SOME (c,cs') => read_string cs' ...`
    is inlined as `DROP 3 (c::cs)`, which `read_char_as_3digits` returns on
    success. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_string_def"]
def readStringHOL : List HolChar → List HolChar → Locn →
    Symbol × Locn × List HolChar
  | [], _s, loc => (.errorS, loc, [])
  | c :: cs, s, loc =>
      if c = 34 then (.stringS s, loc, cs)
      else if c = 10 then (.errorS, nextLine loc, cs)
      else if c ≠ 92 then readStringHOL cs (s ++ [c]) (nextLoc 1 loc)
      else
        match cs with
        | [] => (.errorS, loc, [])
        | x :: rest =>
            match escapeValue x with
            | some v => readStringHOL rest (s ++ [v]) (nextLoc 2 loc)
            | none =>
                if holIsDigit x then
                  if (x :: rest).length < 3 then (.errorS, loc, x :: rest)
                  else
                    match threeDigitsValue (x :: rest) with
                    | none => (.errorS, loc, x :: rest)
                    | some ci =>
                        if ci < 256 then
                          readStringHOL ((x :: rest).drop 3)
                            (s ++ [BitVec.ofNat 8 ci]) (nextLoc 4 loc)
                        else (.errorS, loc, x :: rest)
                else (.errorS, loc, x :: rest)
termination_by str _ _ => str.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- HOL `read_string_thm` (`lexer_funScript.sml:130`): `read_string` leaves at
    most the input length plus the accumulated length unconsumed. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_string_thm"]
theorem readStringHOL_thm :
    ∀ (s t : List HolChar) (l l' : Locn) (x1 : Symbol) (x2 : List HolChar),
      readStringHOL s t l = (x1, l', x2) → x2.length ≤ s.length + t.length := by
  intro s
  have key : ∀ n, ∀ (xs : List HolChar), xs.length = n →
      ∀ (t : List HolChar) (l l' : Locn) (x1 : Symbol) (x2 : List HolChar),
        readStringHOL xs t l = (x1, l', x2) → x2.length ≤ xs.length + t.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro xs hlen t l l' x1 x2 h
      match xs, hlen with
      | [], _ =>
        simp only [readStringHOL, Prod.mk.injEq] at h
        obtain ⟨_, _, rfl⟩ := h
        simp
      | c :: cs, hlen =>
        unfold readStringHOL at h
        by_cases hq : c = 34
        · simp only [hq, ite_true, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          simp only [List.length_cons]
          omega
        · simp only [hq, ite_false] at h
          by_cases hnl : c = 10
          · simp only [hnl, ite_true, Prod.mk.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            simp only [List.length_cons]
            omega
          · simp only [hnl, ite_false] at h
            split at h
            · have hlt : cs.length < n := by
                have : (c :: cs).length = n := hlen
                simp at this ⊢
                omega
              have hrec := ih cs.length hlt cs rfl
              have := hrec (t ++ [c]) (nextLoc 1 l) l' x1 x2 h
              simp at this ⊢
              omega
            · cases cs with
              | nil =>
                simp only [Prod.mk.injEq] at h
                obtain ⟨_, _, rfl⟩ := h
                simp
              | cons x rest =>
                cases hv : escapeValue x with
                | some v =>
                  simp only [hv] at h
                  have hlt : rest.length < n := by
                    have h1 : (c :: x :: rest).length = n := hlen
                    simp at h1 ⊢
                    omega
                  have hrec := ih rest.length hlt rest rfl
                  have := hrec (t ++ [v]) (nextLoc 2 l) l' x1 x2 h
                  simp at this ⊢
                  omega
                | none =>
                  simp only [hv] at h
                  by_cases hd : holIsDigit x
                  · simp only [hd, ite_true] at h
                    by_cases hshort : (x :: rest).length < 3
                    · simp only [hshort, ite_true, Prod.mk.injEq] at h
                      obtain ⟨_, _, rfl⟩ := h
                      simp only [List.length_cons]
                      omega
                    · simp only [hshort, ite_false] at h
                      cases htv : threeDigitsValue (x :: rest) with
                      | none =>
                        simp only [htv] at h
                        obtain ⟨_, _, rfl⟩ := h
                        simp only [List.length_cons]
                        omega
                      | some ci =>
                        simp only [htv] at h
                        by_cases hci : ci < 256
                        · simp only [hci, ite_true] at h
                          have hlt : ((x :: rest).drop 3).length < n := by
                            have h2 : ((x :: rest).drop 3).length =
                                (x :: rest).length - 3 := List.length_drop ..
                            have h3 : (x :: rest).length + 1 = n := by
                              have h1 : (c :: x :: rest).length = n := hlen
                              simpa using h1
                            omega
                          have hrec := ih ((x :: rest).drop 3).length hlt
                            ((x :: rest).drop 3) rfl
                          have := hrec (t ++ [BitVec.ofNat 8 ci]) (nextLoc 4 l) l'
                            x1 x2 h
                          simp at this ⊢
                          omega
                        · simp only [hci, ite_false, Prod.mk.injEq] at h
                          obtain ⟨_, _, rfl⟩ := h
                          simp only [List.length_cons]
                          omega
                  · simp only [hd] at h
                    obtain ⟨_, _, rfl⟩ := h
                    simp only [List.length_cons]
                    omega
  exact key s.length s rfl

/-- HOL `skip_comment_def` (`lexer_funScript.sml:161`): skip a balanced
    comment body, tracking nesting depth `d`; `none` when the input ends
    inside the comment. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "skip_comment_def"]
def skipCommentHOL : List HolChar → Nat → Locn → Option (List HolChar × Locn)
  | [], _, _ => none
  | [_], _, _ => none
  | x :: y :: xs, d, loc =>
      if [x, y] = [(40 : HolChar), 42] then skipCommentHOL xs (d + 1) (nextLoc 2 loc)
      else if [x, y] = [(42 : HolChar), 41] then
        if d = 0 then some (xs, nextLoc 2 loc)
        else skipCommentHOL xs (d - 1) (nextLoc 2 loc)
      else if x.toNat = 10 then skipCommentHOL (y :: xs) d (nextLine loc)
      else skipCommentHOL (y :: xs) d (nextLoc 1 loc)
termination_by xs _ _ => xs.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- HOL `skip_comment_thm` (`lexer_funScript.sml:175`): the remaining input is
    never longer than the input. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "skip_comment_thm"]
theorem skipCommentHOL_thm :
    ∀ (xs : List HolChar) (d : Nat) (l l' : Locn) (str : List HolChar),
      skipCommentHOL xs d l = some (str, l') → str.length ≤ xs.length := by
  intro xs
  have key : ∀ n, ∀ (ys : List HolChar), ys.length = n →
      ∀ (d : Nat) (l l' : Locn) (str : List HolChar),
        skipCommentHOL ys d l = some (str, l') → str.length ≤ ys.length := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen d l l' str h
      match ys, hlen with
      | [], _ => simp [skipCommentHOL] at h
      | [_], _ => simp [skipCommentHOL] at h
      | x :: y :: xs, hlen =>
        simp only [skipCommentHOL] at h
        by_cases hopen : ([x, y] : List HolChar) = [40, 42]
        · simp only [hopen, ite_true] at h
          have hlt : xs.length < n := by
            have : (x :: y :: xs).length = n := hlen
            simp at this ⊢
            omega
          have hrec := ih xs.length hlt xs rfl
          have := hrec (d + 1) (nextLoc 2 l) l' str h
          simp at this ⊢
          omega
        · simp only [hopen, ite_false] at h
          by_cases hclose : ([x, y] : List HolChar) = [42, 41]
          · simp only [hclose, ite_true] at h
            by_cases hd : d = 0
            · simp only [hd, ite_true] at h
              cases h
              simp only [List.length_cons]
              omega
            · simp only [hd, ite_false] at h
              have hlt : xs.length < n := by
                have : (x :: y :: xs).length = n := hlen
                simp at this ⊢
                omega
              have hrec := ih xs.length hlt xs rfl
              have := hrec (d - 1) (nextLoc 2 l) l' str h
              simp at this ⊢
              omega
          · simp only [hclose, ite_false] at h
            have hlt : (y :: xs).length < n := by
              have : (x :: y :: xs).length = n := hlen
              simp at this ⊢
              omega
            have hrec := ih (y :: xs).length hlt (y :: xs) rfl
            by_cases hnl : x.toNat = 10
            · simp only [hnl, ite_true] at h
              have := hrec d (nextLine l) l' str h
              simp at this ⊢
              omega
            · simp only [hnl, ite_false] at h
              have := hrec d (nextLoc 1 l) l' str h
              simp at this ⊢
              omega
  exact key xs.length xs rfl

/-- HOL `read_FFIcall_def` (`lexer_funScript.sml:186`): read the body of a
    `#(` FFI call up to the closing parenthesis, accumulating non-space
    characters reversed. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_FFIcall_def"]
def readFfiCallHOL : List HolChar → List HolChar → Locn →
    Symbol × Locn × List HolChar
  | [], _acc, loc => (.errorS, loc, [])
  | c :: s0, acc, loc =>
      if c = 41 then (.ffiS acc.reverse, nextLoc 2 loc, s0)
      else if c = 10 then (.errorS, loc, s0)
      else if holIsSpace c then readFfiCallHOL s0 acc (nextLoc 1 loc)
      else readFfiCallHOL s0 (c :: acc) (nextLoc 1 loc)

/-- HOL `read_FFIcall_reduces_input` (`lexer_funScript.sml:197`): the
    unconsumed input is never longer than the input. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_FFIcall_reduces_input"]
theorem readFfiCallHOL_reduces :
    ∀ (s0 a : List HolChar) (l0 : Locn) (t : Symbol) (l : Locn) (s : List HolChar),
      readFfiCallHOL s0 a l0 = (t, l, s) → s.length < s0.length + 1 := by
  intro s0
  induction s0 with
  | nil =>
    intro a l0 t l s h
    simp only [readFfiCallHOL, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp
  | cons c s0 ih =>
    intro a l0 t l s h
    unfold readFfiCallHOL at h
    split at h
    · obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons]
      omega
    · split at h
      · obtain ⟨_, _, rfl⟩ := h
        simp only [List.length_cons]
        omega
      · split at h
        · have := ih a (nextLoc 1 l0) t l s h
          simp only [List.length_cons] at this ⊢
          omega
        · have := ih (c :: a) (nextLoc 1 l0) t l s h
          simp only [List.length_cons] at this ⊢
          omega

/-- HOL's `loc with col updated_by (+) n`: the `POSN` column shifted by `n`.
    HOL leaves the other positions unspecified (`ARB`); `UNKNOWNpt` is a
    concretisation, and `read_REPLcommand` only ever sees a `POSN`. -/
def colShift (n : Nat) : Locn → Locn
  | .posn r c => .posn r (c + n)
  | _ => .unknownPt

/-- HOL `read_REPLcommand_def` (`lexer_funScript.sml:206`): read the body of a
    `#{` REPL command up to the closing brace, accumulating non-space
    characters reversed and shifting the column. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_REPLcommand_def"]
def readReplCommandHOL : List HolChar → List HolChar → Locn →
    Symbol × Locn × List HolChar
  | [], _acc, loc => (.errorS, loc, [])
  | c :: s0, acc, loc =>
      if c = 125 then (.ffiS acc.reverse, colShift 2 loc, s0)
      else if c = 10 then (.errorS, loc, s0)
      else if holIsSpace c then readReplCommandHOL s0 acc (colShift 1 loc)
      else readReplCommandHOL s0 (c :: acc) (colShift 1 loc)

/-- HOL `read_REPLcommand_reduces_input` (`lexer_funScript.sml:217`): the
    unconsumed input is never longer than the input. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_REPLcommand_reduces_input"]
theorem readReplCommandHOL_reduces :
    ∀ (s0 a : List HolChar) (l0 : Locn) (t : Symbol) (l : Locn) (s : List HolChar),
      readReplCommandHOL s0 a l0 = (t, l, s) → s.length < s0.length + 1 := by
  intro s0
  induction s0 with
  | nil =>
    intro a l0 t l s h
    simp only [readReplCommandHOL, Prod.mk.injEq] at h
    obtain ⟨_, _, rfl⟩ := h
    simp
  | cons c s0 ih =>
    intro a l0 t l s h
    unfold readReplCommandHOL at h
    split at h
    · obtain ⟨_, _, rfl⟩ := h
      simp only [List.length_cons]
      omega
    · split at h
      · obtain ⟨_, _, rfl⟩ := h
        simp only [List.length_cons]
        omega
      · split at h
        · have := ih a (colShift 1 l0) t l s h
          simp only [List.length_cons] at this ⊢
          omega
        · have := ih (c :: a) (colShift 1 l0) t l s h
          simp only [List.length_cons] at this ⊢
          omega

/-- HOL `isAlphaNumPrime_def` (`lexer_funScript.sml:225`): alphanumeric or one
    of the identifier characters `'` and `_`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "isAlphaNumPrime_def"]
def isAlphaNumPrimeChar (c : HolChar) : Bool := holIsAlphaNum c || c = 39 || c = 95

/-- HOL `read_Ident_ret_def` (`lexer_funScript.sml:229`): with no long
    identifier prefix, return the identifier; otherwise return a `LongS`.  HOL
    leaves `new_loc` and `rest` polymorphic, so the result type is
    `symbol # α # β`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_Ident_ret_def"]
def readIdentRetHOL {α β : Type} (acc : List (List HolChar)) (n : List HolChar)
    (newLoc : α) (rest : β) : Symbol × α × β :=
  if acc.isEmpty then (.otherS n, newLoc, rest)
  else (.longS acc.reverse n, newLoc, rest)

/-- HOL `read_Ident_def` (`lexer_funScript.sml:234`): read an identifier or a
    dotted long identifier, collecting the dot-separated prefixes. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_Ident_def"]
def readIdentHOL : List HolChar → Locn → List (List HolChar) →
    Symbol × Locn × List HolChar
  | [], loc, _ => (.errorS, loc, [])
  | c :: str, loc, acc =>
      if isSingleCharSymbol c then
        if acc.isEmpty then (.otherS [c], nextLoc 1 loc, str)
        else (.errorS, loc, str)
      else if isSymbolChar c then
        let r := readWhile isSymbolChar str [c]
        readIdentRetHOL acc r.1 (nextLoc r.1.length loc) r.2
      else if isAlphaChar c then
        match _hr : readWhile isAlphaNumPrimeChar str [c] with
        | (n, rest) =>
            match rest with
            | [] => readIdentRetHOL acc n (nextLoc n.length loc) rest
            | c1 :: rest1 =>
                if c1 = 46 then readIdentHOL rest1 (nextLoc n.length loc) (n :: acc)
                else readIdentRetHOL acc n (nextLoc n.length loc) rest
      else (.errorS, loc, str)
termination_by str _ _ => str.length
decreasing_by
  all_goals simp_wf
  all_goals
    first
      | omega
      | (have hle := readWhile_thm isAlphaNumPrimeChar str [c] (c1 :: rest1) n _hr
         simp only [List.length_cons] at hle
         omega)

/-- Flapjack helper for `read_Ident_LESS`: the strong induction on the input
    length, since `read_Ident` recurses on a shorter suffix rather than a
    structural subterm.  The alpha branch splits the definition's dependent
    `match` on `read_while` in the hypothesis, which is why the case names are
    positional. -/
private theorem readIdentHOL_less_aux (n : Nat) :
    ∀ (xs : List HolChar), xs.length = n →
      ∀ (loc : Locn) (acc : List (List HolChar)) (s : Symbol) (l : Locn)
        (rest : List HolChar),
        readIdentHOL xs loc acc = (s, l, rest) →
          if xs = [] then rest = [] else rest.length < xs.length := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro xs hlen loc acc s l rest h
    cases xs with
    | nil =>
      rw [readIdentHOL.eq_def] at h
      simp only [Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      rfl
    | cons c str =>
      simp only [List.length_cons] at hlen
      rw [ite_eq_right (by simp)]
      rw [readIdentHOL.eq_def] at h
      dsimp only at h
      by_cases hsingle : isSingleCharSymbol c = true
      · rw [ite_eq_left hsingle] at h
        by_cases hempty : acc.isEmpty = true
        · rw [ite_eq_left hempty] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨_, _, hrest⟩ := h
          subst hrest
          simp only [List.length_cons]
          omega
        · rw [ite_eq_right hempty] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨_, _, hrest⟩ := h
          subst hrest
          simp only [List.length_cons]
          omega
      · by_cases hsym : isSymbolChar c = true
        · rw [ite_eq_right hsingle, ite_eq_left hsym] at h
          cases hrw : readWhile isSymbolChar str [c] with
          | mk nw restw =>
            have hle := readWhile_thm isSymbolChar str [c] restw nw hrw
            rw [hrw] at h
            simp only [List.length_cons]
            unfold readIdentRetHOL at h
            by_cases hempty : acc.isEmpty = true
            · rw [ite_eq_left hempty] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨_, _, hrest⟩ := h
              subst hrest
              omega
            · rw [ite_eq_right hempty] at h
              simp only [Prod.mk.injEq] at h
              obtain ⟨_, _, hrest⟩ := h
              subst hrest
              omega
        · by_cases halpha : isAlphaChar c = true
          · rw [ite_eq_right hsingle, ite_eq_right hsym, ite_eq_left halpha] at h
            simp only [List.length_cons]
            have hle := readWhile_thm isAlphaNumPrimeChar str [c]
              (readWhile isAlphaNumPrimeChar str [c]).2
              (readWhile isAlphaNumPrimeChar str [c]).1 rfl
            split at h
            case h_1 =>
              unfold readIdentRetHOL at h
              by_cases hempty : acc.isEmpty = true
              · rw [ite_eq_left hempty] at h
                simp only [Prod.mk.injEq] at h
                obtain ⟨_, _, hrest⟩ := h
                subst hrest
                omega
              · rw [ite_eq_right hempty] at h
                simp only [Prod.mk.injEq] at h
                obtain ⟨_, _, hrest⟩ := h
                subst hrest
                omega
            case h_2 =>
              rename_i hx hw1 hw2 head tail hw3 hcons hw4
              have hle0 := hle
              rw [hcons] at hle
              simp only [List.length_cons] at hle
              by_cases hdot : head = 46
              · rw [ite_eq_left hdot] at h
                have hih := ih tail.length (by omega) tail rfl
                  (nextLoc (readWhile isAlphaNumPrimeChar str [c]).1.length loc)
                  ((readWhile isAlphaNumPrimeChar str [c]).1 :: acc) s l rest h
                by_cases htail : tail = []
                · rw [ite_eq_left htail] at hih
                  subst hih
                  simp only [List.length_nil]
                  omega
                · rw [ite_eq_right htail] at hih
                  omega
              · rw [ite_eq_right hdot] at h
                unfold readIdentRetHOL at h
                by_cases hempty : acc.isEmpty = true
                · rw [ite_eq_left hempty] at h
                  simp only [Prod.mk.injEq] at h
                  obtain ⟨_, _, hrest⟩ := h
                  subst hrest
                  omega
                · rw [ite_eq_right hempty] at h
                  simp only [Prod.mk.injEq] at h
                  obtain ⟨_, _, hrest⟩ := h
                  subst hrest
                  omega
          · rw [ite_eq_right hsingle, ite_eq_right hsym, ite_eq_right halpha] at h
            simp only [Prod.mk.injEq] at h
            obtain ⟨_, _, hrest⟩ := h
            subst hrest
            simp only [List.length_cons]
            omega

/-- HOL `read_Ident_LESS` (`lexer_funScript.sml:353`): `read_Ident` consumes
    nothing on the empty input and otherwise leaves less input than it was
    given. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_Ident_LESS"]
theorem readIdentHOL_less (xs : List HolChar) (l : Locn) (acc : List (List HolChar))
    (s : Symbol) (loc : Locn) (rest : List HolChar)
    (h : readIdentHOL xs l acc = (s, loc, rest)) :
    if xs = [] then rest = [] else rest.length < xs.length :=
  readIdentHOL_less_aux xs.length xs rfl l acc s loc rest h

/-- HOL `next_sym_def` (`lexer_funScript.sml:255`): read the next source symbol
    from the input, skipping whitespace and comments. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "next_sym_def"]
noncomputable def nextSymHOL : List HolChar → Locn →
    Option (Symbol × Locs × List HolChar)
  | [], _ => none
  | c :: str, loc =>
      let tail := str.tail
      if c = 10 then nextSymHOL str (nextLine loc)
      else if holIsSpace c then nextSymHOL str (nextLoc 1 loc)
      else if holIsDigit c then
        if str ≠ [] ∧ c = 48 ∧ holHd str = 119 then
          match tail with
          | [] => some (.errorS, .locs loc loc, [])
          | first :: rest =>
              if holIsDigit first then
                let r := readWhile holIsDigit tail []
                some (.wordS (holNumFromDecString r.1),
                  .locs loc (nextLoc (r.1.length + 1) loc), r.2)
              else if first = 120 then
                let r := readWhile holIsHexDigit tail.tail []
                some (.wordS (holNumFromHexString r.1),
                  .locs loc (nextLoc (r.1.length + 2) loc), r.2)
              else some (.errorS, .locs loc loc, tail)
        else
          if str ≠ [] ∧ c = 48 ∧ holHd str = 120 then
            let r := readWhile holIsHexDigit tail []
            some (.numberS (Int.ofNat (holNumFromHexString r.1)),
              .locs loc (nextLoc r.1.length loc), r.2)
          else
            let r := readWhile holIsDigit str []
            some (.numberS (Int.ofNat (holNumFromDecString (c :: r.1))),
              .locs loc (nextLoc r.1.length loc), r.2)
      else if c = 126 ∧ str ≠ [] ∧ holIsDigit (holHd str) then
        let r := readWhile holIsDigit str []
        some (.numberS (-(Int.ofNat (holNumFromDecString r.1))),
          .locs loc (nextLoc (r.1.length + 1) loc), r.2)
      else if c = 39 then
        let r := readWhile isAlphaNumPrimeChar str [c]
        some (.otherS r.1, .locs loc (nextLoc (r.1.length - 1) loc), r.2)
      else if c = 34 then
        let r := readStringHOL str [] (nextLoc 1 loc)
        some (r.1, .locs loc r.2.1, r.2.2)
      else if ([42, 41] : List HolChar).isPrefixOf (c :: str) then
        some (.errorS, .locs loc (nextLoc 2 loc), tail)
      else if ([35, 34] : List HolChar).isPrefixOf (c :: str) then
        let r := readStringHOL tail [] (nextLoc 2 loc)
        some (mkCharS r.1, .locs loc r.2.1, r.2.2)
      else if ([35, 40] : List HolChar).isPrefixOf (c :: str) then
        let r := readFfiCallHOL tail [] (nextLoc 2 loc)
        some (r.1, .locs loc r.2.1, r.2.2)
      else if ([40, 42] : List HolChar).isPrefixOf (c :: str) then
        match _hsc : skipCommentHOL tail 0 (nextLoc 2 loc) with
        | none => some (.errorS, .locs loc (nextLoc 2 loc), [])
        | some (rest', loc') => nextSymHOL rest' loc'
      else if c = 95 then some (.otherS [95], .locs loc loc, str)
      else
        let r := readIdentHOL (c :: str) loc []
        some (r.1, .locs loc r.2.1, r.2.2)
termination_by str _ => str.length
decreasing_by
  all_goals simp_wf
  all_goals
    first
      | omega
      | (have hle := skipCommentHOL_thm tail 0 (nextLoc 2 loc) loc' rest' _hsc
         have htail : tail.length ≤ str.length := by
           have htail_eq : tail = str.tail := rfl
           rw [htail_eq, List.length_tail]
           omega
         omega)

/-- Flapjack helper: the rest list returned by `readWhile` is no longer than
    the input it was given (HOL's `read_while_thm` at the returned pair). -/
private theorem readWhile_snd_le (P : HolChar → Bool) (cs acc : List HolChar) :
    (readWhile P cs acc).2.length ≤ cs.length :=
  readWhile_thm P cs acc (readWhile P cs acc).2 (readWhile P cs acc).1 rfl

/-- Flapjack helper: the rest list returned by `readStringHOL` is bounded by
    the input plus the accumulator (HOL's `read_string_thm`). -/
private theorem readStringHOL_snd_le (s t : List HolChar) (l : Locn) :
    (readStringHOL s t l).2.2.length ≤ s.length + t.length :=
  readStringHOL_thm s t l (readStringHOL s t l).2.1 (readStringHOL s t l).1
    (readStringHOL s t l).2.2 rfl

/-- Flapjack helper: the rest list returned by `readFfiCallHOL` is shorter than
    the input plus one (HOL's `read_FFIcall_reduces_input`). -/
private theorem readFfiCallHOL_snd_lt (s0 a : List HolChar) (l0 : Locn) :
    (readFfiCallHOL s0 a l0).2.2.length < s0.length + 1 :=
  readFfiCallHOL_reduces s0 a l0 (readFfiCallHOL s0 a l0).1
    (readFfiCallHOL s0 a l0).2.1 (readFfiCallHOL s0 a l0).2.2 rfl

/-- Flapjack helper: the rest list returned by `readIdentHOL` on non-empty
    input is shorter than the input (HOL's `read_Ident_LESS`). -/
private theorem readIdentHOL_snd_lt (xs : List HolChar) (l : Locn)
    (acc : List (List HolChar)) (hne : xs ≠ []) :
    (readIdentHOL xs l acc).2.2.length < xs.length := by
  have hless := readIdentHOL_less xs l acc (readIdentHOL xs l acc).1
    (readIdentHOL xs l acc).2.1 (readIdentHOL xs l acc).2.2 rfl
  rw [ite_eq_right hne] at hless
  exact hless

/-- Flapjack helper: the tail of a list is no longer than the list. -/
private theorem holTail_length_le (str : List HolChar) : str.tail.length ≤ str.length := by
  cases str with
  | nil => simp
  | cons c rest =>
    show rest.length ≤ rest.length + 1
    omega

/-- HOL `next_sym_LESS` (`lexer_funScript.sml:366`): `next_sym` leaves less
    input than it was given.  Proved by HOL's `next_sym_ind` (Lean's
    `nextSymHOL.induct`), one case per definition branch; each case is closed
    by the corresponding helper bound on the returned rest list or by the
    induction hypothesis for the two recursive calls.  The port is longer than
    HOL's proof (which discharges every branch with `gvs [AllCaseEqs()]` plus
    `imp_res_tac`): Lean has no equivalent all-at-once case explosion, so each
    of the nineteen branches is written out.  Disclosed per Q27. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "next_sym_LESS"]
theorem nextSymHOL_less :
    ∀ (input : List HolChar) (l : Locn) (s : Symbol) (l' : Locs) (rest : List HolChar),
      nextSymHOL input l = some (s, l', rest) → rest.length < input.length := by
  intro input l
  induction input, l using nextSymHOL.induct with
  | case1 loc =>
    intro s l' rest h
    simp only [nextSymHOL] at h
    cases h
  | case2 str loc ih =>
    intro s l' rest h
    simp only [nextSymHOL] at h
    have := ih s l' rest h
    simp only [List.length_cons]
    omega
  | case3 c str loc hnl hsp ih =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_left hsp] at h
    have := ih s l' rest h
    simp only [List.length_cons]
    omega
  | case4 c str loc tl hnl hsp hdig h0w htail =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w] at h
    have htail' : str.tail = [] := htail
    rw [htail'] at h
    dsimp only at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    simp only [List.length_nil, List.length_cons]
    omega
  | case5 c str loc tl hnl hsp hdig h0w x rest0 htail hdigx =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w] at h
    have htail' : str.tail = x :: rest0 := htail
    rw [htail'] at h
    dsimp only at h
    rw [ite_eq_left hdigx] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readWhile_snd_le holIsDigit (x :: rest0) []
    have htl : (x :: rest0).length ≤ str.length := by
      rw [← htail']
      exact holTail_length_le str
    simp only [List.length_cons] at hle htl
    simp only [List.length_cons]
    omega
  | case6 c str loc tl hnl hsp hdig h0w rest0 htail hnd =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w] at h
    have htail' : str.tail = 120 :: rest0 := htail
    rw [htail'] at h
    dsimp only at h
    rw [ite_eq_right hnd] at h
    rw [ite_eq_left rfl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readWhile_snd_le holIsHexDigit rest0 []
    have htl : (120 :: rest0).length ≤ str.length := by
      rw [← htail']
      exact holTail_length_le str
    simp only [List.length_cons] at hle htl
    simp only [List.tail_cons, List.length_cons]
    omega
  | case7 c str loc tl hnl hsp hdig h0w x rest0 htail hnd hx =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w] at h
    have htail' : str.tail = x :: rest0 := htail
    rw [htail'] at h
    dsimp only at h
    rw [ite_eq_right hnd] at h
    rw [ite_eq_right hx] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have htl : (x :: rest0).length ≤ str.length := by
      rw [← htail']
      exact holTail_length_le str
    simp only [List.length_cons] at htl
    simp only [List.length_cons]
    omega
  | case8 c str loc hnl hsp hdig h0w h0x =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_right h0w, ite_eq_left h0x] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readWhile_snd_le holIsHexDigit str.tail []
    have htl := holTail_length_le str
    simp only [List.length_cons]
    omega
  | case9 c str loc hnl hsp hdig h0w h0x =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_right h0w, ite_eq_right h0x] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readWhile_snd_le holIsDigit str []
    simp only [List.length_cons]
    omega
  | case10 c str loc hnl hsp hnd htil =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hnd, ite_eq_left htil] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readWhile_snd_le holIsDigit str []
    simp only [List.length_cons]
    omega
  | case11 str loc h1 h2 h3 h4 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4] at h
    rw [ite_eq_left rfl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readWhile_snd_le isAlphaNumPrimeChar str [39]
    simp only [List.length_cons]
    omega
  | case12 str loc h1 h2 h3 h4 h5 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5] at h
    rw [ite_eq_left rfl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readStringHOL_snd_le str [] (nextLoc 1 loc)
    simp only [List.length_nil, Nat.add_zero] at hle
    simp only [List.length_cons]
    omega
  | case13 c str loc h1 h2 h3 h4 h5 h6 h7 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6] at h
    rw [ite_eq_left h7] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have htl := holTail_length_le str
    simp only [List.length_cons]
    omega
  | case14 c str loc h1 h2 h3 h4 h5 h6 h7 h8 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7] at h
    rw [ite_eq_left h8] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readStringHOL_snd_le str.tail [] (nextLoc 2 loc)
    have htl := holTail_length_le str
    simp only [List.length_nil, Nat.add_zero] at hle
    simp only [List.length_cons]
    omega
  | case15 c str loc h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
      ite_eq_right h8] at h
    rw [ite_eq_left h9] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hle := readFfiCallHOL_snd_lt str.tail [] (nextLoc 2 loc)
    have htl := holTail_length_le str
    simp only [List.length_cons]
    omega
  | case16 c str loc tl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
      ite_eq_right h8, ite_eq_right h9] at h
    rw [ite_eq_left h10] at h
    rw [h11] at h
    dsimp only at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    simp only [List.length_nil, List.length_cons]
    omega
  | case17 c str loc tl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 rest' loc' hsc ih =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
      ite_eq_right h8, ite_eq_right h9] at h
    rw [ite_eq_left h10] at h
    rw [hsc] at h
    dsimp only at h
    have hle := skipCommentHOL_thm str.tail 0 (nextLoc 2 loc) loc' rest' hsc
    have htl := holTail_length_le str
    have := ih s l' rest h
    simp only [List.length_cons]
    omega
  | case18 str loc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
      ite_eq_right h8, ite_eq_right h9, ite_eq_right h10] at h
    rw [ite_eq_left rfl] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    simp only [List.length_cons]
    omega
  | case19 c str loc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
    intro s l' rest h
    rw [nextSymHOL] at h
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6, ite_eq_right h7,
      ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    have hid := readIdentHOL_snd_lt (c :: str) loc [] (by simp)
    simp only [List.length_cons]
    omega

/-- HOL `read_while_EMPTY` (`lexer_funScript.sml:342`, `CONJUNCT1 read_while_def`):
    no input consumes nothing and returns the reversed accumulator.  HOL writes
    the accumulator as `IMPLODE (REVERSE s)`; under the module's `string = char
    list` rendering that is `s.reverse`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "read_while_EMPTY"]
theorem readWhile_nil (P : HolChar → Bool) (s : List HolChar) :
    readWhile P [] s = (s.reverse, []) := rfl

/-- HOL `init_loc_def` (`lexer_funScript.sml:386`): the lexer starts at
    `POSN 0 0`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "init_loc_def"]
def initLoc : Locn := .posn 0 0

/-- HOL `processIdent_def` (`lexer_funScript.sml:400`): a non-empty identifier
    body is an alphanumeric token when its first character is a letter, and a
    symbolic token otherwise; the empty body is a lexical error. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "processIdent_def"]
def processIdent : List HolChar → Token
  | [] => .lexErrorT
  | c :: s => if isAlphaChar c then .alphaT (MlString.implode (c :: s))
      else .symbolT (MlString.implode (c :: s))

/-- HOL `next_token_def` (`lexer_funScript.sml:487`): read the next symbol and
    turn it into the corresponding token, keeping its span and the unconsumed
    input. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "next_token_def"]
noncomputable def nextTokenHOL (input : List HolChar) (loc : Locn) :
    Option (Token × Locs × List HolChar) :=
  match nextSymHOL input loc with
  | none => none
  | some (sym, locs, rest) => some (tokenOfSymbol sym, locs, rest)

/-- HOL `next_token_LESS` (`lexer_funScript.sml:495`): `next_token` leaves less
    input than it was given, inherited from `next_sym` through
    `next_sym_LESS`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "next_token_LESS"]
theorem nextTokenHOL_less (s : Token) (l : Locn) (l' : Locs) (rest : List HolChar)
    (input : List HolChar) (h : nextTokenHOL input l = some (s, l', rest)) :
    rest.length < input.length := by
  unfold nextTokenHOL at h
  cases hsym : nextSymHOL input l with
  | none =>
    rw [hsym] at h
    cases h
  | some p =>
    obtain ⟨sym, locs, rest0⟩ := p
    rw [hsym] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, _, hrest⟩ := h
    subst hrest
    exact nextSymHOL_less input l sym locs rest0 hsym

/-- HOL `lexer_fun_aux_def` (`lexer_funScript.sml:511`): tokenise the input,
    recording each token with its span and continuing past it.  Termination is
    by input length, using `next_token_LESS`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "lexer_fun_aux_def"]
noncomputable def lexerFunAux : List HolChar → Locn → List (Token × Locs)
  | input, loc =>
      match _htok : nextTokenHOL input loc with
      | none => []
      | some (tok, locs, rest) =>
          match locs with
          | .locs l1 l2 => (tok, .locs l1 l2) :: lexerFunAux rest (nextLoc 1 l2)
termination_by input _ => input.length
decreasing_by
  exact nextTokenHOL_less _ _ _ _ _ _htok

/-- HOL `lexer_fun_def` (`lexer_funScript.sml:520`): the lexer starts at
    `init_loc`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "lexer_fun_def"]
noncomputable def lexerFunHOL (input : List HolChar) : List (Token × Locs) :=
  lexerFunAux input initLoc

/-- The depth update of `lex_aux_def`: `let`/`struct`/`sig`/`(` open a level,
    `end`/`)` close one, anything else leaves the depth alone.  Kept as a named
    helper so `lexAux`'s body does not depend on the `nextTokenHOL` equation,
    which would make its `match` dependent and awkward to unfold. -/
def lexDepthAfter (tok : Token) (depth : Nat) : Nat :=
  match tok with
  | .letT | .structT | .sigT | .lparT => depth + 1
  | .endT | .rparT => depth - 1
  | _ => depth

/-- HOL `lex_aux_def` (`lexer_implScript.sml:326`): collect tokens up to the
    first semicolon at nesting depth zero, tracking `let`/`struct`/`sig`/`(` as
    openers and `end`/`)` as closers.  Termination is by input length, using
    `next_token_LESS` as in HOL's `WF_REL_TAC (measure (LENGTH o FST o SND o SND))`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_aux_def"]
noncomputable def lexAux (acc : List (Token × Locs)) (depth : Nat)
    (input : List HolChar) (loc : Locn) :
    Option (List (Token × Locs) × Locn × List HolChar) :=
  match _htok : nextTokenHOL input loc with
  | none => none
  | some (tok, .locs l1 l2, rest) =>
      let acc := (tok, .locs l1 l2) :: acc
      let newloc := nextLoc 1 l2
      if tok == .semicolonT && depth == 0 then
        some (acc.reverse, newloc, rest)
      else lexAux acc (lexDepthAfter tok depth) rest newloc
termination_by input.length
decreasing_by
  exact nextTokenHOL_less _ _ _ _ _ _htok

/-- HOL `lex_until_toplevel_semicolon_def` (`lexer_implScript.sml:349`): start
    `lex_aux` with an empty accumulator at depth zero. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_until_toplevel_semicolon_def"]
noncomputable def lexUntilToplevelSemicolon (input : List HolChar) :
    Locn → Option (List (Token × Locs) × Locn × List HolChar) :=
  lexAux [] 0 input

/-- HOL `lex_aux_LESS` (`[local]`, `lexer_implScript.sml:353`): a successful
    `lex_aux` leaves a strictly shorter tail when the accumulator is empty, and
    never a longer one.  Proved over `lex_aux_ind` (Lean's `lexAux.induct`),
    because the recursive call is on the suffix `next_token` returns, not on the
    syntactic tail of the input. -/
private theorem lexAux_length (acc : List (Token × Locs)) (depth : Nat)
    (input : List HolChar) (loc : Locn) (ts : List (Token × Locs)) (l' : Locn)
    (rest : List HolChar)
    (h : lexAux acc depth input loc = some (ts, l', rest)) :
    (acc = [] → rest.length < input.length) ∧ rest.length ≤ input.length := by
  induction acc, depth, input, loc using lexAux.induct with
  | case1 acc depth input loc htok =>
      rw [lexAux.eq_def, htok] at h
      simp only [] at h
      cases h
  | case2 acc depth input loc tok l1 l2 rest0 htok hsemi =>
      have hless := nextTokenHOL_less tok loc (.locs l1 l2) rest0 input htok
      rw [lexAux.eq_def, htok] at h
      simp only [] at h
      rw [ite_eq_left hsemi] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      exact ⟨fun _ => hless, Nat.le_of_lt hless⟩
  | case3 acc depth input loc tok l1 l2 rest0 htok =>
      rename_i hnsemi ih
      have hless := nextTokenHOL_less tok loc (.locs l1 l2) rest0 input htok
      rw [lexAux.eq_def, htok] at h
      simp only [] at h
      rw [ite_eq_right hnsemi] at h
      have hweak := (ih h).2
      exact ⟨fun _ => Nat.lt_of_le_of_lt hweak hless,
        Nat.le_trans hweak (Nat.le_of_lt hless)⟩

/-- HOL `lex_until_toplevel_semicolon_LESS` (`lexer_implScript.sml:375`): the
    grouping pass always consumes at least one character. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_until_toplevel_semicolon_LESS"]
theorem lexUntilToplevelSemicolon_less (input : List HolChar) (loc : Locn)
    (ts : List (Token × Locs)) (l' : Locn) (rest : List HolChar)
    (h : lexUntilToplevelSemicolon input loc = some (ts, l', rest)) :
    rest.length < input.length := by
  unfold lexUntilToplevelSemicolon at h
  exact (lexAux_length [] 0 input loc ts l' rest h).1 rfl

/-- HOL `lex_impl_all_def` (`lexer_implScript.sml:488`): repeat the top-level
    grouping until the input is exhausted, dropping an incomplete tail.
    Termination is by input length, using `lex_until_toplevel_semicolon_LESS`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_impl_all_def"]
noncomputable def lexImplAll (input : List HolChar) (loc : Locn) :
    List (List (Token × Locs)) :=
  match _htok : lexUntilToplevelSemicolon input loc with
  | none => []
  | some (ts, loc', rest) => ts :: lexImplAll rest loc'
termination_by input.length
decreasing_by
  exact lexUntilToplevelSemicolon_less _ _ _ _ _ _htok

/-- The depth update of `lex_aux_alt_def`: HOL's `MEM token [OtherS "let";
    OtherS "struct"; OtherS "sig"; OtherS "("]` opens a level and
    `MEM token [OtherS ")"; OtherS "end"]` closes one, anything else leaves the
    depth alone.  A named helper for the same reason as `lexDepthAfter`. -/
def lexSymbolDepthAfter (sym : Symbol) (depth : Nat) : Nat :=
  if sym ∈ [.otherS (ofString "let").explode, .otherS (ofString "struct").explode,
            .otherS (ofString "sig").explode, .otherS (ofString "(").explode] then
    depth + 1
  else if sym ∈ [.otherS (ofString ")").explode, .otherS (ofString "end").explode] then
    depth - 1
  else depth
/-- The two depth updates agree: HOL's symbol-level `MEM` tests in
    `lex_aux_alt_def` pick out exactly those symbols whose tokens are the
    `let`/`struct`/`sig`/`(`/`end`/`)` tokens of `lex_aux_def`.  Needed because
    `next_sym` can return any `OtherS s`, so it must hold for every symbol. -/
private theorem lexSymbolDepthAfter_eq (sym : Symbol) (depth : Nat) :
    lexSymbolDepthAfter sym depth = lexDepthAfter (tokenOfSymbol sym) depth := by
  cases sym with
  | otherS s =>
      have h1 : getToken s = Token.letT ↔ s = (ofString "let").explode := by
        simpa only [tokenOfSymbol, Symbol.otherS.injEq, ascii] using
          (tokenOfSymbol_eq_lemma (.otherS s)).1
      have h2 : getToken s = Token.endT ↔ s = (ofString "end").explode := by
        simpa only [tokenOfSymbol, Symbol.otherS.injEq, ascii] using
          (tokenOfSymbol_eq_lemma (.otherS s)).2.1
      have h3 : getToken s = Token.sigT ↔ s = (ofString "sig").explode := by
        simpa only [tokenOfSymbol, Symbol.otherS.injEq, ascii] using
          (tokenOfSymbol_eq_lemma (.otherS s)).2.2.1
      have h4 : getToken s = Token.structT ↔ s = (ofString "struct").explode := by
        simpa only [tokenOfSymbol, Symbol.otherS.injEq, ascii] using
          (tokenOfSymbol_eq_lemma (.otherS s)).2.2.2.1
      have h6 : getToken s = Token.rparT ↔ s = (ofString ")").explode := by
        simpa only [tokenOfSymbol, Symbol.otherS.injEq, ascii] using
          (tokenOfSymbol_eq_lemma (.otherS s)).2.2.2.2.2.1
      have h7 : getToken s = Token.lparT ↔ s = (ofString "(").explode := by
        simpa only [tokenOfSymbol, Symbol.otherS.injEq, ascii] using
          (tokenOfSymbol_eq_lemma (.otherS s)).2.2.2.2.2.2
      simp only [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol, List.mem_cons,
        List.mem_nil_iff, or_false, Symbol.otherS.injEq]
      simp only [← h1, ← h4, ← h3, ← h7, ← h2, ← h6]
      cases hg : getToken s
      all_goals simp_all
  | stringS x => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]
  | charS x => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]
  | numberS x => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]
  | wordS x => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]
  | longS x y => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]
  | ffiS x => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]
  | errorS => simp [lexSymbolDepthAfter, lexDepthAfter, tokenOfSymbol]


/-- HOL `lex_aux_alt_def` (`lexer_implScript.sml:386`): the same grouping as
    `lex_aux`, but over raw symbols instead of tokens, matching `OtherS` spellings
    with `MEM` as HOL does.  Termination is by input length, using
    `next_sym_LESS` as in HOL's `WF_REL_TAC (measure (LENGTH o FST o SND o SND))`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_aux_alt_def"]
noncomputable def lexAuxAlt (acc : List (Symbol × Locs)) (depth : Nat)
    (input : List HolChar) (loc : Locn) :
    Option (List (Symbol × Locs) × Locn × List HolChar) :=
  match _htok : nextSymHOL input loc with
  | none => none
  | some (tok, .locs l1 l2, rest) =>
      let acc := (tok, .locs l1 l2) :: acc
      let newloc := nextLoc 1 l2
      if tok == .otherS (ofString ";").explode && depth == 0 then
        some (acc.reverse, newloc, rest)
      else lexAuxAlt acc (lexSymbolDepthAfter tok depth) rest newloc
termination_by input.length
decreasing_by
  exact nextSymHOL_less _ _ _ _ _ _htok

/-- HOL `lex_until_top_semicolon_alt_def` (`lexer_implScript.sml:407`): start
    `lex_aux_alt` with an empty accumulator at depth zero. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_until_top_semicolon_alt_def"]
noncomputable def lexUntilTopSemicolonAlt (input : List HolChar) :
    Locn → Option (List (Symbol × Locs) × Locn × List HolChar) :=
  lexAuxAlt [] 0 input

/-- HOL `token_of_sym_loc_def` (`lexer_implScript.sml:456`): lift `token_of_sym`
    over a symbol/span pair. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "token_of_sym_loc_def"]
def tokenOfSymLoc : Symbol × Locs → Token × Locs
  | (t, l) => (tokenOfSymbol t, l)

/-- HOL `lex_aux_alt_thm`'s general form (`lexer_implScript.sml:460`), before
    HOL's `Q.SPECL [`[]`,`0`]` specialisation: the symbol-level grouping maps
    onto the token-level grouping through `token_of_sym_loc`.  Untagged, a
    proof stepping stone for the exported specialised statement. -/
private theorem lexAuxAltThmGeneral (acc : List (Symbol × Locs)) (depth : Nat)
    (input : List HolChar) (loc : Locn) :
    (match lexAuxAlt acc depth input loc with
     | none => lexAux (acc.map tokenOfSymLoc) depth input loc = none
     | some (ts, rest) =>
         lexAux (acc.map tokenOfSymLoc) depth input loc = some (ts.map tokenOfSymLoc, rest)) := by
  induction acc, depth, input, loc using lexAuxAlt.induct with
  | case1 acc depth input loc htok =>
      have hnt : nextTokenHOL input loc = none := by
        rw [nextTokenHOL, htok]
      have h1 : lexAuxAlt acc depth input loc = none := by
        rw [lexAuxAlt.eq_def, htok]
      have h2 : lexAux (acc.map tokenOfSymLoc) depth input loc = none := by
        rw [lexAux.eq_def, hnt]
      simp only [h1, h2]
  | case2 acc depth input loc tok l1 l2 rest0 htok hsemi =>
      have hnt : nextTokenHOL input loc = some (tokenOfSymbol tok, .locs l1 l2, rest0) := by
        rw [nextTokenHOL, htok]
      have hs1 : (tok == .otherS (ofString ";").explode) = true := by
        have h := hsemi
        simp only [Bool.and_eq_true] at h
        exact h.1
      have hs2 : (depth == 0) = true := by
        have h := hsemi
        simp only [Bool.and_eq_true] at h
        exact h.2
      have hq : tokenOfSymbol tok = Token.semicolonT := by
        refine (tokenOfSymbol_eq_lemma tok).2.2.2.2.1.mpr ?_
        rw [beq_iff_eq] at hs1
        exact hs1
      have htokT : (tokenOfSymbol tok == Token.semicolonT && depth == 0) = true := by
        rw [hq, hs2]
        rfl
      have h1 : lexAuxAlt acc depth input loc =
          some (((tok, .locs l1 l2) :: acc).reverse, nextLoc 1 l2, rest0) := by
        rw [lexAuxAlt.eq_def, htok]
        simp only []
        rw [ite_eq_left hsemi]
      have h2 : lexAux (acc.map tokenOfSymLoc) depth input loc =
          some (((tokenOfSymbol tok, .locs l1 l2) :: acc.map tokenOfSymLoc).reverse,
            nextLoc 1 l2, rest0) := by
        rw [lexAux.eq_def, hnt]
        simp only []
        rw [ite_eq_left htokT]
      simp only [h1, h2, List.map_reverse,
        List.reverse_cons, List.map_append, List.map_cons, List.map_nil, tokenOfSymLoc]
  | case3 acc depth input loc tok l1 l2 rest0 htok =>
      rename_i hnsemi ih
      have hnt : nextTokenHOL input loc = some (tokenOfSymbol tok, .locs l1 l2, rest0) := by
        rw [nextTokenHOL, htok]
      have htokT : ¬(tokenOfSymbol tok == Token.semicolonT && depth == 0) = true := by
        intro hc
        have hd0 : (depth == 0) = true := by
          have h := hc
          simp only [Bool.and_eq_true] at h
          exact h.2
        have hsem : (tokenOfSymbol tok == Token.semicolonT) = true := by
          have h := hc
          simp only [Bool.and_eq_true] at h
          exact h.1
        have hsym : tok = .otherS (ofString ";").explode := by
          have h := (tokenOfSymbol_eq_lemma tok).2.2.2.2.1.mp (beq_iff_eq.1 hsem)
          simpa only [ascii] using h
        have hbeq : (tok == .otherS (ofString ";").explode) = true := beq_iff_eq.2 hsym
        rw [hbeq, hd0] at hnsemi
        exact absurd rfl hnsemi
      have hd : lexDepthAfter (tokenOfSymbol tok) depth = lexSymbolDepthAfter tok depth :=
        (lexSymbolDepthAfter_eq tok depth).symm
      have h1 : lexAuxAlt acc depth input loc =
          lexAuxAlt ((tok, .locs l1 l2) :: acc) (lexSymbolDepthAfter tok depth) rest0
            (nextLoc 1 l2) := by
        rw [lexAuxAlt.eq_def, htok]
        simp only []
        rw [ite_eq_right hnsemi]
      have h2 : lexAux (acc.map tokenOfSymLoc) depth input loc =
          lexAux ((tokenOfSymbol tok, .locs l1 l2) :: acc.map tokenOfSymLoc)
            (lexSymbolDepthAfter tok depth) rest0 (nextLoc 1 l2) := by
        rw [lexAux.eq_def, hnt]
        simp only []
        rw [ite_eq_right htokT]
        rw [hd]
      simp only [h1, h2]
      exact ih

/-- HOL `lex_aux_alt_thm` (`lexer_implScript.sml:460`): the symbol-level
    grouping maps onto the token-level grouping through `token_of_sym_loc`, at
    the empty accumulator and depth zero HOL specialises it to with
    `Q.SPECL [`[]`,`0`]`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_aux_alt_thm"]
theorem lexAuxAltThm (input : List HolChar) (loc : Locn) :
    (match lexAuxAlt [] 0 input loc with
     | none => lexAux [] 0 input loc = none
     | some (ts, rest) => lexAux [] 0 input loc = some (ts.map tokenOfSymLoc, rest)) := by
  cases h : lexAuxAlt [] 0 input loc with
  | none =>
    have hg := lexAuxAltThmGeneral [] 0 input loc
    simp only [h, List.map_nil] at hg ⊢
    exact hg
  | some p =>
    obtain ⟨ts, rest⟩ := p
    have hg := lexAuxAltThmGeneral [] 0 input loc
    simp only [h, List.map_nil] at hg ⊢
    exact hg

/-- HOL `lex_until_top_semicolon_alt_thm` (`lexer_implScript.sml:476`): the
    two entry points agree through `token_of_sym_loc`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_until_top_semicolon_alt_thm"]
theorem lexUntilTopSemicolonAlt_thm (input : List HolChar) (loc : Locn) :
    (match lexUntilTopSemicolonAlt input loc with
     | none => lexUntilToplevelSemicolon input loc = none
     | some (ts, rest) =>
         lexUntilToplevelSemicolon input loc = some (ts.map tokenOfSymLoc, rest)) := by
  have h := lexAuxAltThm input loc
  cases hs : lexAuxAlt [] 0 input loc with
  | none =>
    simp only [lexUntilTopSemicolonAlt, lexUntilToplevelSemicolon, hs] at h ⊢
    exact h
  | some p =>
    obtain ⟨ts, rest⟩ := p
    simp only [lexUntilTopSemicolonAlt, lexUntilToplevelSemicolon, hs] at h ⊢
    exact h

/-- HOL `lex_aux_alt_LESS` (`[local]`, `lexer_implScript.sml:411`): the
    symbol-level grouping leaves a strictly shorter tail when the accumulator is
    empty, and never a longer one.  The counterpart of `lexAux_length`, over
    `lexAuxAlt.induct` (HOL's `lex_aux_alt_ind`). -/
private theorem lexAuxAlt_length (acc : List (Symbol × Locs)) (depth : Nat)
    (input : List HolChar) (loc : Locn) (ts : List (Symbol × Locs)) (l' : Locn)
    (rest : List HolChar)
    (h : lexAuxAlt acc depth input loc = some (ts, l', rest)) :
    (acc = [] → rest.length < input.length) ∧ rest.length ≤ input.length := by
  induction acc, depth, input, loc using lexAuxAlt.induct with
  | case1 acc depth input loc htok =>
      rw [lexAuxAlt.eq_def, htok] at h
      simp only [] at h
      cases h
  | case2 acc depth input loc tok l1 l2 rest0 htok hsemi =>
      have hless := nextSymHOL_less input loc tok (.locs l1 l2) rest0 htok
      rw [lexAuxAlt.eq_def, htok] at h
      simp only [] at h
      rw [ite_eq_left hsemi] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      exact ⟨fun _ => hless, Nat.le_of_lt hless⟩
  | case3 acc depth input loc tok l1 l2 rest0 htok =>
      rename_i hnsemi ih
      have hless := nextSymHOL_less input loc tok (.locs l1 l2) rest0 htok
      rw [lexAuxAlt.eq_def, htok] at h
      simp only [] at h
      rw [ite_eq_right hnsemi] at h
      have hweak := (ih h).2
      exact ⟨fun _ => Nat.lt_of_le_of_lt hweak hless,
        Nat.le_trans hweak (Nat.le_of_lt hless)⟩

/-- HOL `lex_until_top_semicolon_alt_LESS` (`lexer_implScript.sml:432`): the
    symbol-level grouping pass always consumes at least one character. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_until_top_semicolon_alt_LESS"]
theorem lexUntilTopSemicolonAlt_less (input : List HolChar) (loc : Locn)
    (ts : List (Symbol × Locs)) (l' : Locn) (rest : List HolChar)
    (h : lexUntilTopSemicolonAlt input loc = some (ts, l', rest)) :
    rest.length < input.length := by
  unfold lexUntilTopSemicolonAlt at h
  exact (lexAuxAlt_length [] 0 input loc ts l' rest h).1 rfl

/-- HOL `toplevel_semi_dex_def` (`lexer_funScript.sml:540`): the index just past
    the first top-level semicolon, tracking the `let`/`struct`/`sig`/`(` nesting
    in `d` and the position in `i`. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "toplevel_semi_dex_def"]
def toplevelSemiDex {α : Type} : Nat → Nat → List (Token × α) → Option Nat
  | _, _, [] => none
  | i, d, (h, _) :: t =>
      if h = .semicolonT ∧ d = 0 then some (i + 1)
      else if h = .letT then toplevelSemiDex (i + 1) (d + 1) t
      else if h = .structT then toplevelSemiDex (i + 1) (d + 1) t
      else if h = .sigT then toplevelSemiDex (i + 1) (d + 1) t
      else if h = .lparT then toplevelSemiDex (i + 1) (d + 1) t
      else if h = .endT then toplevelSemiDex (i + 1) (d - 1) t
      else if h = .rparT then toplevelSemiDex (i + 1) (d - 1) t
      else toplevelSemiDex (i + 1) d t

/-- Flapjack helper for the `split_top_level_semi` termination: a found index
    is at least one, so dropping it shortens the list.  HOL's
    `toplevel_semi_dex_non0` (`lexer_funScript.sml:553`) is the same fact, a
    `[local]` theorem with no exported counterpart. -/
private theorem toplevelSemiDex_pos {α : Type} (i d : Nat) (toks : List (Token × α)) (j : Nat)
    (h : toplevelSemiDex i d toks = some j) : 0 < j := by
  induction toks generalizing i d j with
  | nil =>
    simp only [toplevelSemiDex] at h
    exact absurd h (by simp)
  | cons x t ih =>
    obtain ⟨h1, l1⟩ := x
    simp only [toplevelSemiDex] at h
    repeat' (split at h)
    all_goals
      first
        | exact ih _ _ _ h
        | (simp only [Option.some.injEq] at h
           omega)

/-- Flapjack helper: the index search stops on an empty token list. -/
private theorem toplevelSemiDex_nil {α : Type} (i d : Nat) :
    toplevelSemiDex i d ([] : List (Token × α)) = none := rfl

/-- HOL `split_top_level_semi_def` (`lexer_funScript.sml:564`): split a token
    list at each top-level semicolon, dropping the separator itself. -/
@[hol "cakeml/semantics/lexer_funScript.sml" "split_top_level_semi_def"]
noncomputable def splitTopLevelSemi {α : Type} : List (Token × α) → List (List (Token × α))
  | toks =>
      match _h : toplevelSemiDex 0 0 toks with
      | none => []
      | some i => toks.take i :: splitTopLevelSemi (toks.drop i)
termination_by toks => toks.length
decreasing_by
  have hpos := toplevelSemiDex_pos 0 0 toks i _h
  have hne : toks.length ≠ 0 := by
    intro h0
    have hnil : toks = [] := List.eq_nil_of_length_eq_zero h0
    subst hnil
    rw [toplevelSemiDex_nil] at _h
    cases _h
  rw [List.length_drop]
  exact Nat.sub_lt (Nat.pos_of_ne_zero hne) hpos

end Flapjack.CakeParser.LexerHOL
