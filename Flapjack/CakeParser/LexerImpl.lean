module

public import Flapjack.CakeParser.Lexer
public import Flapjack.CakeParser.LexerHOL
public import Flapjack.Misc.ASCIInumbers

@[expose] public section

/-! CakeML's top-level semicolon grouping over the functional lexer output. -/
namespace Flapjack.CakeParser.LexerImpl
open Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString
open Flapjack.CakeParser.Lexer
open Flapjack.CakeParser.LexerHOL

/-- Collect tokens through the first semicolon at nesting depth zero. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_aux_tokens_def"]
def lexAuxTokens (acc : List (Token × Locs)) (depth : Nat) : List (Token × Locs) →
    Option (List (Token × Locs) × List (Token × Locs))
  | [] => none
  | (token, loc) :: rest =>
      let acc := (token, loc) :: acc
      if token == .semicolonT && depth == 0 then some (acc.reverse, rest)
      else
        let depth := match token with
          | .letT | .structT | .sigT | .lparT => depth + 1
          | .endT | .rparT => depth - 1
          | _ => depth
        lexAuxTokens acc depth rest

/-- Produce complete top-level chunks; incomplete trailing tokens are dropped
as in the original. Fuel exhaustion is reported separately. -/
def lexAllTokensFuel : Nat → List (Token × Locs) → Option (List (List (Token × Locs)))
  | 0, _ => none
  | fuel + 1, input =>
      match lexAuxTokens [] 0 input with
      | none => some []
      | some (chunk, rest) => do pure (chunk :: (← lexAllTokensFuel fuel rest))

/-- Original `lex_until_toplevel_semicolon_tokens_def`: group from a fresh
accumulator at depth zero. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_until_toplevel_semicolon_tokens_def"]
def lexUntilToplevelSemicolonTokens (input : List (Token × Locs)) :
    Option (List (Token × Locs) × List (Token × Locs)) :=
  lexAuxTokens [] 0 input

/-- Original `lex_aux_tokens_LESS` (`[local]`): every chunk returned leaves a
strictly shorter tail when the accumulator is empty, and never a longer one.
This is the termination measure for `lex_impl_all_tokens_def`. -/
private theorem lexAuxTokens_length (acc : List (Token × Locs)) (depth : Nat)
    (input : List (Token × Locs)) (chunk rest : List (Token × Locs))
    (h : lexAuxTokens acc depth input = some (chunk, rest)) :
    (acc = [] → rest.length < input.length) ∧ rest.length ≤ input.length := by
  induction input generalizing acc depth with
  | nil => simp [lexAuxTokens] at h
  | cons x xs ih =>
      simp only [lexAuxTokens] at h
      by_cases hsemi : (x.1 == .semicolonT && depth == 0) = true
      · rw [if_pos hsemi] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        refine ⟨fun _ => ?_, ?_⟩
        · simp
        · simp
      · rw [if_neg hsemi] at h
        obtain ⟨d', hd⟩ :
            ∃ d' : Nat, lexAuxTokens ((x.1, x.2) :: acc) d' xs = some (chunk, rest) :=
          ⟨_, h⟩
        have hle := (ih ((x.1, x.2) :: acc) d' hd).2
        simp only [List.length_cons]
        exact ⟨fun _ => by omega, by omega⟩

/-- Original `lex_impl_all_tokens_def`: split a token stream into chunks at
top-level semicolons, dropping any trailing incomplete chunk. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lex_impl_all_tokens_def"]
def lexImplAllTokens (input : List (Token × Locs)) : List (List (Token × Locs)) :=
  match _htok : lexUntilToplevelSemicolonTokens input with
  | none => []
  | some (chunk, rest) => chunk :: lexImplAllTokens rest
termination_by input.length
decreasing_by
  simp only [lexUntilToplevelSemicolonTokens] at _htok
  exact (lexAuxTokens_length [] 0 input chunk rest _htok).1 rfl

/-- Original `unhex_alt_def`: hexadecimal-digit decode with a zero fallback. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "unhex_alt_def"]
def unhexAlt (c : HolChar) : Nat :=
  if holIsHexDigit c then holUnhex c else 0

/-- Original `num_from_dec_string_alt_def`: decimal decode via `unhex_alt`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "num_from_dec_string_alt_def"]
def numFromDecStringAlt : List HolChar → Nat := holS2n 10 unhexAlt

/-- Original `num_from_hex_string_alt_def`: hexadecimal decode via `unhex_alt`. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "num_from_hex_string_alt_def"]
def numFromHexStringAlt : List HolChar → Nat := holS2n 16 unhexAlt

/-- Original `next_sym_alt_def` (`lexer_implScript.sml:177`): the same
    character scanner as `next_sym` (Lean `nextSymHOL`) but reading numbers
    through the `unhex_alt`-based `num_from_dec_string_alt` /
    `num_from_hex_string_alt` decoders. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "next_sym_alt_def"]
noncomputable def nextSymAlt : List HolChar → Locn →
    Option (Symbol × Locs × List HolChar)
  | [], _ => none
  | c :: str, loc =>
      let tail := str.tail
      if c = 10 then nextSymAlt str (nextLine loc)
      else if holIsSpace c then nextSymAlt str (nextLoc 1 loc)
      else if holIsDigit c then
        if str ≠ [] ∧ c = 48 ∧ holHd str = 119 then
          match tail with
          | [] => some (.errorS, .locs loc loc, [])
          | first :: rest =>
              if holIsDigit first then
                let r := readWhile holIsDigit tail []
                some (.wordS (numFromDecStringAlt r.1),
                  .locs loc (nextLoc (r.1.length + 1) loc), r.2)
              else if first = 120 then
                let r := readWhile holIsHexDigit tail.tail []
                some (.wordS (numFromHexStringAlt r.1),
                  .locs loc (nextLoc (r.1.length + 2) loc), r.2)
              else some (.errorS, .locs loc loc, tail)
        else
          if str ≠ [] ∧ c = 48 ∧ holHd str = 120 then
            let r := readWhile holIsHexDigit tail []
            some (.numberS (Int.ofNat (numFromHexStringAlt r.1)),
              .locs loc (nextLoc r.1.length loc), r.2)
          else
            let r := readWhile holIsDigit str []
            some (.numberS (Int.ofNat (numFromDecStringAlt (c :: r.1))),
              .locs loc (nextLoc r.1.length loc), r.2)
      else if c = 126 ∧ str ≠ [] ∧ holIsDigit (holHd str) then
        let r := readWhile holIsDigit str []
        some (.numberS (-(Int.ofNat (numFromDecStringAlt r.1))),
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
        | some (rest', loc') => nextSymAlt rest' loc'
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

end Flapjack.CakeParser.LexerImpl