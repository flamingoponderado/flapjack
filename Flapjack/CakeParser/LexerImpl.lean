module

public import Flapjack.CakeParser.Lexer
public import Flapjack.Misc.ASCIInumbers

@[expose] public section

/-! CakeML's top-level semicolon grouping over the functional lexer output. -/
namespace Flapjack.CakeParser.LexerImpl
open Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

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

end Flapjack.CakeParser.LexerImpl
