module

public import Flapjack.Basis.Pure.MlString
public import Flapjack.Basis.Pure.MlString.Ops
public import Flapjack.Misc.Location
public import Flapjack.Misc.ASCIInumbers
public import Flapjack.Misc.ListEl
public import Flapjack.Misc.MiscThe
public import Flapjack.HolRef

@[expose] public section

/-! Faithful HOL-shaped lexer port for `cakeml/pancake/parser/panLexerScript.sml`.

HOL's `string` is `char list`, so every string-valued argument and result is a
`List HolChar`; HOL `mlstring` is the faithful `MlString` carrier. Positions are
the reviewed `Flapjack.Misc.Location` carriers. -/
namespace Flapjack.Pancake.Parser

open Flapjack.Basis.Pure.MlString Flapjack.Misc.Location

/-- Exact port of HOL `panLexer$keyword`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "keyword"]
inductive Keyword where
  | skipK | stK | stwK | st8K | st16K | st32K | ifK | elseK | whileK
  | brK | contK | throwK | retK | ticK | varK | tryK | catchK | biwK | namedK
  | ldsK | ld8K | ldwK | ld16K | ld32K | baseK | topK | inK | funK | exportK
  | trueK | falseK | inlineK | exceptionK
  deriving DecidableEq, Repr

/-- Exact port of HOL `panLexer$token`; `string` fields are `List HolChar` and
    `mlstring` fields are the faithful `MlString` carrier. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "token"]
inductive Token where
  | andT | orT | boolAndT | boolOrT | xorT | notT | arrowT
  | eqT | neqT | lessT | greaterT | geqT | leqT | lowerT | higherT | higheqT
  | loweqT | plusT | minusT | dotT | starT
  | lslT | lsrT | asrT | rorT
  | intT (value : Int) | identT (name : List HolChar)
  | foreignIdent (name : List HolChar)
  | lParT | rParT | commaT | semiT | colonT | addrT
  | lBrakT | rBrakT | lCurT | rCurT
  | assignT | staticT | noinlineT | defaultShT
  | keywordT (keyword : Keyword)
  | annotCommentT (text : List HolChar)
  | lexErrorT (message : MlString)
  deriving DecidableEq, Repr

/-- Exact port of HOL `panLexer$atom`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "atom"]
inductive Atom where
  | numberA (value : Int)
  | wordA (text : List HolChar)
  | symA (text : List HolChar)
  | errA (message : MlString)
  | annotCommentA (text : List HolChar)
  deriving DecidableEq, Repr

/-- Original `isAtom_singleton_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "isAtom_singleton_def"]
def isAtomSingleton (c : HolChar) : Bool :=
  (ofString "+-^*().,;:[]{}").explode.contains c

/-- Original `isAtom_begin_group_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "isAtom_begin_group_def"]
def isAtomBeginGroup (c : HolChar) : Bool :=
  (ofString "#=><!&|").explode.contains c

/-- Original `isAtom_in_group_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "isAtom_in_group_def"]
def isAtomInGroup (c : HolChar) : Bool :=
  (ofString "=<>|&+").explode.contains c

/-- Original `isAlphaNumOrWild_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "isAlphaNumOrWild_def"]
def isAlphaNumOrWild (c : HolChar) : Bool := holIsAlphaNum c || c == 95

/-- Original `isLexErrorT_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "isLexErrorT_def"]
def isLexErrorT : Token → Bool
  | .lexErrorT _ => true
  | .andT => false
  | .orT => false
  | .boolAndT => false
  | .boolOrT => false
  | .xorT => false
  | .notT => false
  | .arrowT => false
  | .eqT => false
  | .neqT => false
  | .lessT => false
  | .greaterT => false
  | .geqT => false
  | .leqT => false
  | .lowerT => false
  | .higherT => false
  | .higheqT => false
  | .loweqT => false
  | .plusT => false
  | .minusT => false
  | .dotT => false
  | .starT => false
  | .lslT => false
  | .lsrT => false
  | .asrT => false
  | .rorT => false
  | .intT _ => false
  | .identT _ => false
  | .foreignIdent _ => false
  | .lParT => false
  | .rParT => false
  | .commaT => false
  | .semiT => false
  | .colonT => false
  | .addrT => false
  | .lBrakT => false
  | .rBrakT => false
  | .lCurT => false
  | .rCurT => false
  | .assignT => false
  | .staticT => false
  | .noinlineT => false
  | .defaultShT => false
  | .keywordT _ => false
  | .annotCommentT _ => false

/-- Original `dest_lexErrorT_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "dest_lexErrorT_def"]
def destLexErrorT : Token → Option MlString
  | .lexErrorT msg => some msg
  | .andT => none
  | .orT => none
  | .boolAndT => none
  | .boolOrT => none
  | .xorT => none
  | .notT => none
  | .arrowT => none
  | .eqT => none
  | .neqT => none
  | .lessT => none
  | .greaterT => none
  | .geqT => none
  | .leqT => none
  | .lowerT => none
  | .higherT => none
  | .higheqT => none
  | .loweqT => none
  | .plusT => none
  | .minusT => none
  | .dotT => none
  | .starT => none
  | .lslT => none
  | .lsrT => none
  | .asrT => none
  | .rorT => none
  | .intT _ => none
  | .identT _ => none
  | .foreignIdent _ => none
  | .lParT => none
  | .rParT => none
  | .commaT => none
  | .semiT => none
  | .colonT => none
  | .addrT => none
  | .lBrakT => none
  | .rBrakT => none
  | .lCurT => none
  | .rCurT => none
  | .assignT => none
  | .staticT => none
  | .noinlineT => none
  | .defaultShT => none
  | .keywordT _ => none
  | .annotCommentT _ => none

/-- Original `get_token_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "get_token_def"]
def getToken (s : List HolChar) : Token :=
  if s = (ofString "&&").explode then .boolAndT
  else if s = (ofString "||").explode then .boolOrT
  else if s = (ofString "&").explode then .andT
  else if s = (ofString "|").explode then .orT
  else if s = (ofString "^").explode then .xorT
  else if s = (ofString "==").explode then .eqT
  else if s = (ofString "=>").explode then .arrowT
  else if s = (ofString "!=").explode then .neqT
  else if s = (ofString "<").explode then .lessT
  else if s = (ofString ">").explode then .greaterT
  else if s = (ofString ">=").explode then .geqT
  else if s = (ofString "<=").explode then .leqT
  else if s = (ofString "<+").explode then .lowerT
  else if s = (ofString ">+").explode then .higherT
  else if s = (ofString ">=+").explode then .higheqT
  else if s = (ofString "<=+").explode then .loweqT
  else if s = (ofString "!").explode then .notT
  else if s = (ofString "+").explode then .plusT
  else if s = (ofString "-").explode then .minusT
  else if s = (ofString "*").explode then .starT
  else if s = (ofString ".").explode then .dotT
  else if s = (ofString "<<").explode then .lslT
  else if s = (ofString ">>>").explode then .lsrT
  else if s = (ofString ">>").explode then .asrT
  else if s = (ofString "#>>").explode then .rorT
  else if s = (ofString "(").explode then .lParT
  else if s = (ofString ")").explode then .rParT
  else if s = (ofString ",").explode then .commaT
  else if s = (ofString ";").explode then .semiT
  else if s = (ofString ":").explode then .colonT
  else if s = (ofString "[").explode then .lBrakT
  else if s = (ofString "]").explode then .rBrakT
  else if s = (ofString "{").explode then .lCurT
  else if s = (ofString "}").explode then .rCurT
  else if s = (ofString "=").explode then .assignT
  else
    .lexErrorT (MlString.concat
      [ofString "Unrecognised symbolic token: ", MlString.implode s])

/-- Flapjack helper: under HOL's `2 <= LENGTH s` guard, `EL 0 s` agrees with
the computable `s[0]? = some ...`; there is no separate HOL declaration. -/
theorem holEl_zero_eq_some (s : List HolChar) (c : HolChar) :
    (2 ≤ s.length ∧ holEl 0 s = c) ↔ (2 ≤ s.length ∧ s[0]? = some c) := by
  constructor
  · rintro ⟨hlen, hget⟩
    have h0 : 0 < s.length := by omega
    have hget' : s[0] = c := by
      rw [← hget, holEl_eq_getElem 0 s h0]
    refine ⟨hlen, ?_⟩
    rw [List.getElem?_eq_getElem h0, hget']
  · rintro ⟨hlen, hget⟩
    refine ⟨hlen, ?_⟩
    have h0 : 0 < s.length := by omega
    rw [List.getElem?_eq_getElem h0] at hget
    have hget' := Option.some.inj hget
    rw [holEl_eq_getElem 0 s h0, hget']

/-- Flapjack helper: HOL's guarded `cs ≠ "" ∧ isDigit (HD cs)` agrees with the
computable `cs.head?.map holIsDigit = some true`; there is no separate HOL
declaration. -/
theorem holHd_guard_eq (cs : List HolChar) :
    (cs ≠ [] ∧ holIsDigit (holHd cs) = true) ↔
      (cs.head?.map holIsDigit = some true) := by
  cases cs with
  | nil => simp
  | cons c cs => simp [holHd]

/-- Original `get_keyword_def`. Its `2 <= LENGTH s ∧ EL 0 s = #"@"` guard is
rendered as `2 ≤ s.length ∧ s[0]? = some 64`, justified by
`holEl_zero_eq_some`, so the definition is computable. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "get_keyword_def"]
def getKeyword (s : List HolChar) : Token :=
  if s = (ofString "skip").explode then .keywordT .skipK
  else if s = (ofString "st").explode then .keywordT .stK
  else if s = (ofString "stw").explode then .keywordT .stwK
  else if s = (ofString "st8").explode then .keywordT .st8K
  else if s = (ofString "st16").explode then .keywordT .st16K
  else if s = (ofString "st32").explode then .keywordT .st32K
  else if s = (ofString "if").explode then .keywordT .ifK
  else if s = (ofString "else").explode then .keywordT .elseK
  else if s = (ofString "while").explode then .keywordT .whileK
  else if s = (ofString "break").explode then .keywordT .brK
  else if s = (ofString "continue").explode then .keywordT .contK
  else if s = (ofString "throw").explode then .keywordT .throwK
  else if s = (ofString "return").explode then .keywordT .retK
  else if s = (ofString "tick").explode then .keywordT .ticK
  else if s = (ofString "var").explode then .keywordT .varK
  else if s = (ofString "in").explode then .keywordT .inK
  else if s = (ofString "try").explode then .keywordT .tryK
  else if s = (ofString "catch").explode then .keywordT .catchK
  else if s = (ofString "lds").explode then .keywordT .ldsK
  else if s = (ofString "ldw").explode then .keywordT .ldwK
  else if s = (ofString "ld8").explode then .keywordT .ld8K
  else if s = (ofString "ld16").explode then .keywordT .ld16K
  else if s = (ofString "ld32").explode then .keywordT .ld32K
  else if s = (ofString "@base").explode then .keywordT .baseK
  else if s = (ofString "@top").explode then .keywordT .baseK
  else if s = (ofString "@biw").explode then .keywordT .biwK
  else if s = (ofString "true").explode then .keywordT .trueK
  else if s = (ofString "false").explode then .keywordT .falseK
  else if s = (ofString "fun").explode then .keywordT .funK
  else if s = (ofString "export").explode then .keywordT .exportK
  else if s = (ofString "inline").explode then .keywordT .inlineK
  else if s = (ofString "exception").explode then .keywordT .exceptionK
  else if s = (ofString "struct").explode then .keywordT .namedK
  else if s = (ofString "").explode then
    .lexErrorT (ofString "Expected keyword, found empty string")
  else if 2 ≤ s.length ∧ s[0]? = some (64 : HolChar) then
    .foreignIdent (s.drop 1)
  else .identT s

/-- Original `token_of_atom_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "token_of_atom_def"]
def tokenOfAtom : Atom → Token
  | .numberA i => .intT i
  | .wordA s => getKeyword s
  | .symA s => getToken s
  | .errA s => .lexErrorT s
  | .annotCommentA s => .annotCommentT s

/-- Original `read_while_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "read_while_def"]
def readWhile (P : HolChar → Bool) : List HolChar → List HolChar →
    List HolChar × List HolChar
  | [], s => (s.reverse, [])
  | c :: cs, s => if P c then readWhile P cs (c :: s) else (s.reverse, c :: cs)

/-- Original `read_while_thm`. Q27 disclosure: HOL proves this in 2 proof lines
    with `Induct_on`/`rw`/`gvs`/`metis_tac`; the Lean structural induction writes
    the two cases out in 16 lines (about 8x), with no private helper. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "read_while_thm"]
theorem readWhile_thm (P : HolChar → Bool) (input s s' rest : List HolChar)
    (h : readWhile P input s = (s', rest)) :
    rest.length ≤ input.length := by
  induction input generalizing s s' rest with
  | nil =>
    simp only [readWhile, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    simp
  | cons c cs ih =>
    cases hP : P c with
    | true =>
      simp only [readWhile, hP] at h
      have := ih (c :: s) s' rest h
      simp only [List.length_cons] at this ⊢
      omega
    | false =>
      simp only [readWhile, hP] at h
      obtain ⟨_, rfl⟩ := h
      simp

/-- The rest list returned by `readWhile` is no longer than its input. -/
private theorem readWhile_snd_le (P : HolChar → Bool) (cs acc : List HolChar) :
    (readWhile P cs acc).2.length ≤ cs.length :=
  readWhile_thm P cs acc (readWhile P cs acc).1 (readWhile P cs acc).2 rfl

/-- Original `next_loc_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "next_loc_def"]
def nextLoc (n : Nat) : Locn → Locn
  | .posn r c => .posn r (c + n)
  | x => x

/-- Original `next_line_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "next_line_def"]
def nextLine : Locn → Locn
  | .posn r _ => .posn (r + 1) 0
  | x => x

/-- Original `loc_row_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "loc_row_def"]
def locRow (n : Nat) : Locn := .posn n 1

/-- Original `skip_comment_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "skip_comment_def"]
def skipComment : List HolChar → Locn → Nat → Option (Locn × Nat)
  | [], _, _ => none
  | x :: xs, loc, i =>
      if x = (10 : HolChar) then some (nextLine loc, i + 1)
      else skipComment xs (nextLoc 1 loc) (i + 1)

/-- Original `skip_block_comment_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "skip_block_comment_def"]
def skipBlockComment : List HolChar → Locn → Nat → Option (Locn × Nat × Nat)
  | [], _, _ => none
  | [_], _, _ => none
  | x :: y :: xs, loc, i =>
      if (x = (42 : HolChar) ∧ y = 47) ∨ (x = 64 ∧ y = 47) then
        some (nextLoc 2 loc, i, i + 2)
      else if x = (10 : HolChar) then
        skipBlockComment (y :: xs) (nextLine loc) (i + 1)
      else skipBlockComment (y :: xs) (nextLoc 1 loc) (i + 1)

/-- Original `unhex_alt_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "unhex_alt_def"]
def unhexAlt (x : HolChar) : Nat :=
  if holIsHexDigit x then holUnhex x else 0

/-- Original `num_from_dec_string_alt_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "num_from_dec_string_alt_def"]
def numFromDecStringAlt : List HolChar → Nat := holS2n 10 unhexAlt

/-- Original `next_atom_def`. HOL's guarded `cs ≠ "" ∧ isDigit (HD cs)` is
rendered as `cs.head?.map holIsDigit = some true`, justified by
`holHd_guard_eq`, so the definition is computable. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "next_atom_def"]
def nextAtom : List HolChar → Locn →
    Option (Atom × Locs × List HolChar)
  | [], _ => none
  | c :: cs, loc =>
      if c = (10 : HolChar) then nextAtom cs (nextLine loc)
      else if holIsSpace c then nextAtom cs (nextLoc 1 loc)
      else if holIsDigit c then
        let r := readWhile holIsDigit cs [c]
        some (.numberA (Int.ofNat (numFromDecStringAlt r.1)),
          .locs loc (nextLoc r.1.length loc), r.2)
      else if c = (45 : HolChar) ∧ cs.head?.map holIsDigit = some true then
        let r := readWhile holIsDigit cs []
        some (.numberA ((0 : Int) - Int.ofNat (numFromDecStringAlt r.1)),
          .locs loc (nextLoc r.1.length loc), r.2)
      else if ([47, 47] : List HolChar).isPrefixOf (c :: cs) then
        match skipComment cs.tail (nextLoc 2 loc) 0 with
        | none =>
            some (.errA (ofString "Malformed comment"),
              .locs loc (nextLoc 2 loc), [])
        | some (loc', len) => nextAtom (cs.drop (len + 1)) loc'
      else if ([47, 64] : List HolChar).isPrefixOf (c :: cs) then
        match skipBlockComment cs.tail (nextLoc 3 loc) 0 with
        | none =>
            some (.errA (ofString "Malformed comment"),
              .locs loc (nextLoc 3 loc), [])
        | some (loc', i, len) =>
            some (.annotCommentA (cs.tail.take i), .locs loc loc',
              cs.drop (len + 1))
      else if ([47, 42] : List HolChar).isPrefixOf (c :: cs) then
        match skipBlockComment cs.tail (nextLoc 2 loc) 0 with
        | none =>
            some (.errA (ofString "Malformed comment"),
              .locs loc (nextLoc 2 loc), [])
        | some (loc', _, len) => nextAtom (cs.drop (len + 1)) loc'
      else if isAtomSingleton c then
        some (.symA [c], .locs loc loc, cs)
      else if isAtomBeginGroup c then
        let r := readWhile isAtomInGroup cs [c]
        some (.symA r.1, .locs loc (nextLoc (r.1.length - 1) loc), r.2)
      else if isAlphaChar c ∨ c = (64 : HolChar) ∨ c = (95 : HolChar) then
        let r := readWhile isAlphaNumOrWild cs [c]
        some (.wordA r.1, .locs loc (nextLoc r.1.length loc), r.2)
      else
        some (.errA (MlString.concat
          [ofString "Unrecognised symbol: ", chrToStr c]),
          .locs loc loc, cs)
termination_by input _ => input.length
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- Original `next_atom_LESS`. Q27 disclosure: HOL proves this in 8 proof lines
    by `recInduct` with `imp_res_tac read_while_thm` and `EVERY_CASE_TAC`; Lean
    writes one case per `nextAtom` branch in 162 lines plus the 1-line private
    helper `readWhile_snd_le` (163 total, about 20x), as required to keep every
    branch explicit and computable. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "next_atom_LESS"]
theorem nextAtom_less :
    ∀ (input : List HolChar) (l : Locn) (s : Atom) (l' : Locs)
      (rest : List HolChar),
      nextAtom input l = some (s, l', rest) → rest.length < input.length := by
  intro input l
  induction input, l using nextAtom.induct with
  | case1 loc =>
      intro s l' rest h
      simp only [nextAtom] at h
      cases h
  | case2 cs loc ih =>
      intro s l' rest h
      simp only [nextAtom] at h
      have := ih s l' rest h
      simp only [List.length_cons] at this ⊢
      omega
  | case3 c cs loc hnl hsp ih =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_left hsp] at h
      have := ih s l' rest h
      simp only [List.length_cons] at this ⊢
      omega
  | case4 c cs loc hnl hsp hdig =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      have hle := readWhile_snd_le holIsDigit cs [c]
      simp only [List.length_cons] at hle ⊢
      omega
  | case5 c cs loc hnl hsp hdig hneg =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_left hneg] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      have hle := readWhile_snd_le holIsDigit cs []
      simp only [List.length_cons] at hle ⊢
      omega
  | case6 c cs loc hnl hsp hdig hneg hc1 hnone =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_left hc1] at h
      rw [hnone] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      simp only [List.length_nil, List.length_cons]
      omega
  | case7 c cs loc hnl hsp hdig hneg hc1 loc' len hsome ih =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_left hc1] at h
      rw [hsome] at h
      dsimp only at h
      have hrec := ih s l' rest h
      simp only [List.length_drop, List.length_cons] at hrec ⊢
      omega
  | case8 c cs loc hnl hsp hdig hneg hc1 hc2 hnone =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_left hc2] at h
      rw [hnone] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      simp only [List.length_nil, List.length_cons]
      omega
  | case9 c cs loc hnl hsp hdig hneg hc1 hc2 loc' i len hsome =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_left hc2] at h
      rw [hsome] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      simp only [List.length_drop, List.length_cons]
      omega
  | case10 c cs loc hnl hsp hdig hneg hc1 hc2 hc3 hnone =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_left hc3] at h
      rw [hnone] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      simp only [List.length_nil, List.length_cons]
      omega
  | case11 c cs loc hnl hsp hdig hneg hc1 hc2 hc3 loc' i len hsome ih =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_left hc3] at h
      rw [hsome] at h
      dsimp only at h
      have hrec := ih s l' rest h
      simp only [List.length_drop, List.length_cons] at hrec ⊢
      omega
  | case12 c cs loc hnl hsp hdig hneg hc1 hc2 hc3 hsing =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_right hc3, ite_eq_left hsing] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      simp only [List.length_cons]
      omega
  | case13 c cs loc hnl hsp hdig hneg hc1 hc2 hc3 hsing hbeg =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_right hc3, ite_eq_right hsing, ite_eq_left hbeg] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      have hle := readWhile_snd_le isAtomInGroup cs [c]
      simp only [List.length_cons] at hle ⊢
      omega
  | case14 c cs loc hnl hsp hdig hneg hc1 hc2 hc3 hsing hbeg halpha =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_right hc3, ite_eq_right hsing, ite_eq_right hbeg,
        ite_eq_left halpha] at h
      dsimp only at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      have hle := readWhile_snd_le isAlphaNumOrWild cs [c]
      simp only [List.length_cons] at hle ⊢
      omega
  | case15 c cs loc hnl hsp hdig hneg hc1 hc2 hc3 hsing hbeg halpha =>
      intro s l' rest h
      rw [nextAtom] at h
      rw [ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hdig,
        ite_eq_right hneg, ite_eq_right hc1, ite_eq_right hc2,
        ite_eq_right hc3, ite_eq_right hsing, ite_eq_right hbeg,
        ite_eq_right halpha] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, hrest⟩ := h
      subst hrest
      simp only [List.length_cons]
      omega

/-- Original `next_token_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "next_token_def"]
def nextToken (input : List HolChar) (loc : Locn) :
    Option (Token × Locs × List HolChar) :=
  match nextAtom input loc with
  | none => none
  | some (atom, locs, rest) => some (tokenOfAtom atom, locs, rest)

/-- Original `next_token_LESS`. Q27 disclosure: HOL proves this in 1 proof line;
    the Lean case split on `nextAtom` is 11 lines (about 11x), with no private
    helper. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "next_token_LESS"]
theorem nextToken_less :
    ∀ (s : Token) (l : Locn) (l' : Locs) (rest input : List HolChar),
      nextToken input l = some (s, l', rest) → rest.length < input.length := by
  intro s l l' rest input h
  unfold nextToken at h
  cases ha : nextAtom input l with
  | none =>
      simp only [ha] at h
      cases h
  | some p =>
      obtain ⟨atom, locs, rest0⟩ := p
      simp only [ha, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact nextAtom_less input l atom locs rest0 ha

/-- Original `init_loc_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "init_loc_def"]
def initLoc : Locn := .posn 1 1

/-- Original `pancake_lex_aux_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "pancake_lex_aux_def"]
def pancakeLexAux : List HolChar → Locn → List (Token × Locs)
  | input, loc =>
      match _htok : nextToken input loc with
      | none => []
      | some (token, .locs locB locE, rest) =>
          (token, .locs locB locE) :: pancakeLexAux rest locE
termination_by input _ => input.length
decreasing_by
  exact nextToken_less token loc (.locs locB locE) rest input _htok

/-- Original `pancake_lex_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "pancake_lex_def"]
def pancakeLex (input : List HolChar) : List (Token × Locs) :=
  pancakeLexAux input initLoc

/-- Original `safe_pancake_lex_def`. -/
@[hol "cakeml/pancake/parser/panLexerScript.sml" "safe_pancake_lex_def"]
def safePancakeLex (input : List HolChar) :
    Sum (List (Token × Locs)) (List (MlString × Locs)) :=
  let output := pancakeLex input
  match output.filter (fun entry => isLexErrorT entry.1) with
  | [] => .inl output
  | error :: errors =>
      .inr ((error :: errors).map fun entry =>
        (miscThe (ofString "") (destLexErrorT entry.1), entry.2))

end Flapjack.Pancake.Parser
