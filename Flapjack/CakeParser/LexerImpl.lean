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
      · rw [ite_eq_left hsemi] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨_, rfl⟩ := h
        refine ⟨fun _ => ?_, ?_⟩
        · simp
        · simp
      · rw [ite_eq_right hsemi] at h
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

/-- `lexerFunAux` at an exhausted input. -/
private theorem lexerFunAux_nil (input : List HolChar) (loc : Locn)
    (h : nextTokenHOL input loc = none) : lexerFunAux input loc = [] := by
  rw [lexerFunAux]
  split
  · rfl
  · rename_i tok locs rest hsome
    rw [h] at hsome
    cases hsome

/-- `lexerFunAux` at a produced token. -/
private theorem lexerFunAux_cons (input : List HolChar) (loc : Locn) (tok : Token)
    (locs : Locs) (rest : List HolChar)
    (h : nextTokenHOL input loc = some (tok, locs, rest)) :
    lexerFunAux input loc = (tok, locs) :: lexerFunAux rest (nextLoc 1 locs.2) := by
  rw [lexerFunAux]
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i tok' locs' rest' hsome
    rw [h] at hsome
    simp only [Option.some.injEq, Prod.mk.injEq] at hsome
    obtain ⟨rfl, rfl, rfl⟩ := hsome
    cases locs
    rfl

/-- The token-level grouping's inline depth update is `lexDepthAfter`, stated
    as a rewrite so both sides of a comparison carry the same depth term.
    `simp only` respects the equation side conditions, where `rw` would apply
    the catch-all clause and drop the update. -/
private theorem lexAuxTokens_unfold (acc : List (Token × Locs)) (d : Nat) (tok : Token)
    (locs : Locs) (rest : List (Token × Locs)) :
    lexAuxTokens acc d ((tok, locs) :: rest) =
      (let acc := (tok, locs) :: acc
       if tok == .semicolonT && d == 0 then some (acc.reverse, rest)
       else lexAuxTokens acc (lexDepthAfter tok d) rest) := by
  simp only [lexAuxTokens, lexDepthAfter]
  rfl

/-- Original `lex_aux_tokens_thm_1[local]` (`lexer_implScript.sml:555`): the
    token-level grouping of the functional lexer's output agrees with the
    character-level grouping, and the remaining characters re-lex to the
    remaining tokens. -/
private theorem lexAuxTokens_thm_1 :
    ∀ (input : List HolChar) (l : Locn) (acc : List (Token × Locs)) (d : Nat)
      (res1 : Option (List (Token × Locs) × List (Token × Locs)))
      (res2 : Option (List (Token × Locs) × Locn × List HolChar)),
      lexAuxTokens acc d (lexerFunAux input l) = res1 →
      lexAux acc d input l = res2 →
      (match res2 with
       | none => res1 = none
       | some (ts, l', rest) => res1 = some (ts, lexerFunAux rest l')) := by
  intro input l
  induction input, l using lexerFunAux.induct with
  | case1 input loc htok =>
      intro acc d res1 res2 h1 h2
      have hlt : lexAuxTokens acc d (lexerFunAux input loc) = none := by
        rw [lexerFunAux_nil input loc htok]
        rfl
      have hla : lexAux acc d input loc = none := by
        rw [lexAux.eq_def, htok]
      rw [hlt] at h1
      rw [hla] at h2
      rw [← h2, ← h1]
  | case2 input loc tok rest l1 l2 htok =>
      rename_i ih
      intro acc d res1 res2 h1 h2
      rw [lexerFunAux_cons input loc tok (.locs l1 l2) rest htok] at h1
      rw [lexAuxTokens_unfold] at h1
      have hla : lexAux acc d input loc =
          (let acc := (tok, .locs l1 l2) :: acc
           if (tok == .semicolonT && d == 0) = true
           then some (acc.reverse, nextLoc 1 l2, rest)
           else lexAux acc (lexDepthAfter tok d) rest (nextLoc 1 l2)) := by
        rw [lexAux.eq_def, htok]
      rw [hla] at h2
      by_cases hsemi : (tok == .semicolonT && d == 0) = true
      · rw [ite_eq_left hsemi] at h1 h2
        rw [← h2]
        exact h1.symm
      · rw [ite_eq_right hsemi] at h1 h2
        exact ih ((tok, .locs l1 l2) :: acc) (lexDepthAfter tok d) res1 res2 h1 h2

/-- Original `lex_aux_tokens_thm[local]` (`lexer_implScript.sml:578`): the
    curried form of `lex_aux_tokens_thm_1` HOL derives with
    `SIMP_RULE std_ss []`. -/
private theorem lexAuxTokens_thm (input : List HolChar) (l : Locn)
    (acc : List (Token × Locs)) (d : Nat)
    (res2 : Option (List (Token × Locs) × Locn × List HolChar)) :
    lexAux acc d input l = res2 →
    (match res2 with
     | none => lexAuxTokens acc d (lexerFunAux input l) = none
     | some (ts, l', rest) =>
         lexAuxTokens acc d (lexerFunAux input l) = some (ts, lexerFunAux rest l')) := by
  intro h2
  exact lexAuxTokens_thm_1 input l acc d _ res2 rfl h2

/-- Original `lex_impl_all_tokens_thm[local]` (`lexer_implScript.sml:580`):
    grouping the functional lexer's token stream chunk by chunk agrees with
    grouping the character stream. -/
private theorem lexImplAll_tokens_thm (input : List HolChar) (l : Locn) :
    lexImplAll input l = lexImplAllTokens (lexerFunAux input l) := by
  induction input, l using lexImplAll.induct with
  | case1 input loc htok =>
      have htok' : lexAux [] 0 input loc = none := htok
      have ht : lexAuxTokens [] 0 (lexerFunAux input loc) = none :=
        lexAuxTokens_thm input loc [] 0 none htok'
      rw [lexImplAll]
      rw [htok]
      simp only []
      rw [lexImplAllTokens]
      rw [lexUntilToplevelSemicolonTokens, ht]
  | case2 input loc ts loc' rest =>
      rename_i htok ih
      have htok' : lexAux [] 0 input loc = some (ts, loc', rest) := htok
      have ht : lexAuxTokens [] 0 (lexerFunAux input loc) = some (ts, lexerFunAux rest loc') :=
        lexAuxTokens_thm input loc [] 0 (some (ts, loc', rest)) htok'
      rw [lexImplAll]
      rw [htok]
      simp only []
      rw [lexImplAllTokens]
      rw [lexUntilToplevelSemicolonTokens, ht]
      simp only []
      rw [ih]

/-- The Boolean semicolon/depth test of `lex_aux_tokens` as the proposition
    `toplevel_semi_dex` writes it. -/
private theorem semicolonDepth_iff (h : Token) (d : Nat) :
    (h == .semicolonT && d == 0) = true ↔ (h = .semicolonT ∧ d = 0) := by
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]

/-- `toplevel_semi_dex` with the depth update factored as `lexDepthAfter`, so it
    can be compared clause by clause with `lex_aux_tokens`. -/
private theorem toplevelSemiDex_cons {α : Type} (i d : Nat) (h : Token) (loc : α)
    (t : List (Token × α)) :
    toplevelSemiDex i d ((h, loc) :: t) =
      (if h = .semicolonT ∧ d = 0 then some (i + 1)
       else toplevelSemiDex (i + 1) (lexDepthAfter h d) t) := by
  rw [toplevelSemiDex]
  by_cases hs : h = .semicolonT ∧ d = 0
  · rw [ite_eq_left hs, ite_eq_left hs]
  · rw [ite_eq_right hs, ite_eq_right hs]
    cases h
    all_goals simp [lexDepthAfter]

/-- Original `lex_aux_tokens_thm_1[local]`'s second declaration
    (`lexer_implScript.sml:593`): the token grouping finds the same top-level
    semicolon index as `toplevel_semi_dex`, and the consumed prefix is exactly
    the reversed accumulator plus the input. -/
private theorem lexAuxTokens_dex_thm_1 (input : List (Token × Locs)) (d : Nat)
    (acc : List (Token × Locs)) :
    (match lexAuxTokens acc d input with
     | none => toplevelSemiDex acc.length d input = none
     | some (toks, rest) =>
         toplevelSemiDex acc.length d input = some toks.length ∧
         acc.reverse ++ input = toks ++ rest) := by
  induction input generalizing d acc with
  | nil =>
      simp only [lexAuxTokens, toplevelSemiDex]
  | cons x xs ih =>
      obtain ⟨h, loc⟩ := x
      rw [lexAuxTokens_unfold acc d h loc xs]
      rw [toplevelSemiDex_cons acc.length d h loc xs]
      by_cases hsemi : (h == .semicolonT && d == 0) = true
      · rw [ite_eq_left hsemi]
        rw [ite_eq_left ((semicolonDepth_iff h d).mp hsemi)]
        simp only [List.length_reverse, List.length_cons,
          List.length_append, List.length_nil, List.nil_append, List.reverse_cons,
          List.cons_append, List.append_assoc]
        simp
      · rw [ite_eq_right hsemi]
        rw [ite_eq_right (fun hc => hsemi ((semicolonDepth_iff h d).mpr hc))]
        simpa only [List.length_cons, List.reverse_cons, List.cons_append,
          List.nil_append, List.append_assoc] using ih (lexDepthAfter h d) ((h, loc) :: acc)

/-- Original `lex_aux_tokens_thm[local]`'s second declaration
    (`lexer_implScript.sml:614`): HOL's `Q.SPECL [`input`,`0`,`[]`] |> SIMP_RULE
    std_ss [LENGTH]` specialisation of `lexAuxTokens_dex_thm_1`. -/
private theorem lexAuxTokens_dex_thm (input : List (Token × Locs)) :
    (match lexAuxTokens [] 0 input with
     | none => toplevelSemiDex 0 0 input = none
     | some (toks, rest) =>
         toplevelSemiDex 0 0 input = some toks.length ∧ input = toks ++ rest) := by
  simpa only [List.length_nil, List.reverse_nil, List.nil_append] using
    lexAuxTokens_dex_thm_1 input 0 []

/-- Original `split_top_level_semi_thm[local]` (`lexer_implScript.sml:617`):
    splitting at each top-level semicolon gives the same chunks as the
    token-level grouping. -/
private theorem splitTopLevelSemi_thm (input : List (Token × Locs)) :
    splitTopLevelSemi input = lexImplAllTokens input := by
  induction input using splitTopLevelSemi.induct with
  | case1 toks =>
      rename_i hidx
      have hdex := lexAuxTokens_dex_thm toks
      have htok : lexAuxTokens [] 0 toks = none := by
        cases h : lexAuxTokens [] 0 toks with
        | none => rfl
        | some p =>
            obtain ⟨a, b⟩ := p
            rw [h] at hdex
            obtain ⟨h1, -⟩ := hdex
            rw [hidx] at h1
            exact absurd h1 (by simp)
      rw [splitTopLevelSemi]
      dsimp only
      rw [hidx]
      rw [lexImplAllTokens, lexUntilToplevelSemicolonTokens, htok]
  | case2 toks i idx =>
      rename_i hidx ih
      have hdex := lexAuxTokens_dex_thm toks
      cases h : lexAuxTokens [] 0 toks with
      | none =>
          rw [h] at hdex
          rw [hdex] at hidx
          exact absurd hidx (by simp)
      | some p =>
          obtain ⟨a, b⟩ := p
          rw [h] at hdex
          obtain ⟨h1, h2⟩ := hdex
          have hi : idx = a.length := by
            rw [h1] at hidx
            exact (Option.some.inj hidx).symm
          rw [splitTopLevelSemi]
          dsimp only
          rw [hidx]
          rw [lexImplAllTokens, lexUntilToplevelSemicolonTokens, h]
          simp only []
          have hi2 : i = a ++ b := h2
          rw [hi2] at ih
          simp only [hi, h2, List.take_left, List.drop_left] at ih ⊢
          rw [ih]

/-- Original `lexer_correct` (`lexer_implScript.sml:631`): the executable
    lexer's top-level splitting equals the original token-level grouping. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "lexer_correct"]
theorem lexer_correct (input : List HolChar) (l : Locn) :
    splitTopLevelSemi (lexerFunAux input l) = lexImplAll input l := by
  rw [splitTopLevelSemi_thm, lexImplAll_tokens_thm input l]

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

/-- A digit is always a hexadecimal digit. -/
private theorem holIsDigit_imp_hexDigit (c : HolChar) (h : holIsDigit c = true) :
    holIsHexDigit c = true := by
  simp only [holIsDigit] at h
  simp only [holIsHexDigit, h, Bool.true_or]

/-- Original `EVERY_isDigit_imp[local]` (`lexer_implScript.sml:247`): on a
    digit list `UNHEX` and `unhex_alt` agree, because a digit is a hex digit. -/
private theorem everyIsDigitImp (x : List HolChar) (h : ∀ c ∈ x, holIsDigit c = true) :
    x.map holUnhex = x.map unhexAlt := by
  refine List.map_congr_left ?_
  intro c hc
  have hd : holIsDigit c = true := h c hc
  have hhex : holIsHexDigit c = true := holIsDigit_imp_hexDigit c hd
  simp only [unhexAlt, hhex, ite_true]

/-- Original `toNum_rw[local]` (`lexer_implScript.sml:254`).  HOL's `toNum` is
    an overload for `num_from_dec_string`, so this is the decimal decoder
    equality on a digit list. -/
private theorem toNumRw (x : List HolChar) (h : ∀ c ∈ x, holIsDigit c = true) :
    holNumFromDecString x = numFromDecStringAlt x := by
  simp only [holNumFromDecString, numFromDecStringAlt, holS2n]
  rw [List.map_reverse, List.map_reverse, everyIsDigitImp x h]

/-- Original `EVERY_isHexDigit_imp[local]` (`lexer_implScript.sml:264`). -/
private theorem everyIsHexDigitImp (x : List HolChar) (h : ∀ c ∈ x, holIsHexDigit c = true) :
    x.map holUnhex = x.map unhexAlt := by
  refine List.map_congr_left ?_
  intro c hc
  have hd : holIsHexDigit c = true := h c hc
  simp only [unhexAlt, hd, ite_true]

/-- Original `num_from_hex_string_rw[local]` (`lexer_implScript.sml:271`). -/
private theorem numFromHexStringRw (x : List HolChar) (h : ∀ c ∈ x, holIsHexDigit c = true) :
    holNumFromHexString x = numFromHexStringAlt x := by
  simp only [holNumFromHexString, numFromHexStringAlt, holS2n]
  rw [List.map_reverse, List.map_reverse, everyIsHexDigitImp x h]

/-- Original `read_while_P_lem[local]` (`lexer_implScript.sml:288`): every
    character `read_while` emits satisfies the predicate, given that the
    accumulator does.  HOL carries the invariant on the accumulated `string`
    (`EVERY P rest`) and reads it off `IMPLODE (REVERSE acc)`; here the
    accumulator is the reversed list itself, so the invariant is membership
    in `s` and the emitted list is `s.reverse`. -/
private theorem readWhileP_lem (ls s : List HolChar) (P : HolChar → Bool)
    (x y : List HolChar) (hr : ∀ c ∈ s, P c = true)
    (h : readWhile P ls s = (x, y)) : ∀ c ∈ x, P c = true := by
  induction ls generalizing s x y with
  | nil =>
    simp only [readWhile, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    intro c hc
    exact hr c (List.mem_reverse.mp hc)
  | cons c cs ih =>
    cases hP : P c with
    | true =>
      simp only [readWhile, hP] at h
      refine ih (c :: s) x y ?_ h
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hP
      · exact hr d hd
    | false =>
      simp only [readWhile, hP] at h
      obtain ⟨rfl, -⟩ := h
      intro d hd
      exact hr d (List.mem_reverse.mp hd)

/-- Original `read_while_P[local]` (`lexer_implScript.sml:300`): the empty
    accumulator case of `read_while_P_lem`. -/
private theorem readWhileP (ls : List HolChar) (P : HolChar → Bool)
    (x y : List HolChar) (h : readWhile P ls [] = (x, y)) : ∀ c ∈ x, P c = true :=
  readWhileP_lem ls [] P x y (by
    intro c hc
    simp at hc) h

/-- Original `next_sym_eq` (`lexer_implScript.sml:307`): the two scanners
    agree.  The definitions differ only in the number decoders
    (`UNHEX`-based `num_from_dec_string` / `num_from_hex_string` versus the
    `unhex_alt`-based `_alt` forms), so every branch is either syntactically
    identical or closed by `toNumRw` / `numFromHexStringRw` under the
    `readWhileP` invariant. -/
@[hol "cakeml/compiler/parsing/lexer_implScript.sml" "next_sym_eq"]
theorem nextSym_eq (x : List HolChar) (l : Locn) : nextSymHOL x l = nextSymAlt x l := by
  induction x, l using nextSymHOL.induct with
  | case1 loc =>
      conv_lhs => rw [nextSymHOL]
      conv_rhs => rw [nextSymAlt]
  | case2 str loc ih =>
      conv_lhs => rw [nextSymHOL, ite_eq_left rfl]
      conv_rhs => rw [nextSymAlt, ite_eq_left rfl]
      exact ih
  | case3 c str loc hnl hsp ih =>
      conv_lhs => rw [nextSymHOL, ite_eq_right hnl, ite_eq_left hsp]
      conv_rhs => rw [nextSymAlt, ite_eq_right hnl, ite_eq_left hsp]
      exact ih
  | case4 c str loc tl hnl hsp hdig h0w htail =>
      have htail' : str.tail = [] := htail
      conv_lhs => rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
      conv_rhs => rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
  | case5 c str loc tl hnl hsp hdig h0w x rest0 htail hdigx =>
      have htail' : str.tail = x :: rest0 := htail
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
        dsimp only
        rw [ite_eq_left hdigx]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
        dsimp only
        rw [ite_eq_left hdigx]
      set rr := readWhile holIsDigit (x :: rest0) [] with hr
      have hP : ∀ d ∈ rr.1, holIsDigit d = true :=
        readWhileP (x :: rest0) holIsDigit rr.1 rr.2 hr.symm
      rw [toNumRw rr.1 hP]
  | case6 c str loc tl hnl hsp hdig h0w rest0 htail hnd =>
      have htail' : str.tail = 120 :: rest0 := htail
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
        dsimp only
        rw [ite_eq_right hnd, ite_eq_left rfl]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
        dsimp only
        rw [ite_eq_right hnd, ite_eq_left rfl]
      set rr := readWhile holIsHexDigit (120 :: rest0).tail [] with hr
      have hP : ∀ d ∈ rr.1, holIsHexDigit d = true :=
        readWhileP (120 :: rest0).tail holIsHexDigit rr.1 rr.2 hr.symm
      rw [numFromHexStringRw rr.1 hP]
  | case7 c str loc tl hnl hsp hdig h0w x rest0 htail hnd hx =>
      have htail' : str.tail = x :: rest0 := htail
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
        dsimp only
        rw [ite_eq_right hnd, ite_eq_right hx]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_left h0w, htail']
        dsimp only
        rw [ite_eq_right hnd, ite_eq_right hx]
  | case8 c str loc hnl hsp hdig h0w h0x =>
      conv_lhs => rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_right h0w, ite_eq_left h0x]
      conv_rhs => rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_right h0w, ite_eq_left h0x]
      dsimp only
      set rr := readWhile holIsHexDigit str.tail [] with hr
      have hP : ∀ d ∈ rr.1, holIsHexDigit d = true :=
        readWhileP str.tail holIsHexDigit rr.1 rr.2 hr.symm
      rw [numFromHexStringRw rr.1 hP]
  | case9 c str loc hnl hsp hdig h0w h0x =>
      conv_lhs => rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_right h0w, ite_eq_right h0x]
      conv_rhs => rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_left hdig, ite_eq_right h0w, ite_eq_right h0x]
      dsimp only
      set rr := readWhile holIsDigit str [] with hr
      have hrP : ∀ d ∈ rr.1, holIsDigit d = true :=
        readWhileP str holIsDigit rr.1 rr.2 hr.symm
      have hP : ∀ d ∈ c :: rr.1, holIsDigit d = true := by
        intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        · exact hdig
        · exact hrP d hd
      rw [toNumRw (c :: rr.1) hP]
  | case10 c str loc hnl hsp hnd htil =>
      conv_lhs => rw [nextSymHOL, ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hnd, ite_eq_left htil]
      conv_rhs => rw [nextSymAlt, ite_eq_right hnl, ite_eq_right hsp, ite_eq_right hnd, ite_eq_left htil]
      dsimp only
      set rr := readWhile holIsDigit str [] with hr
      have hP : ∀ d ∈ rr.1, holIsDigit d = true :=
        readWhileP str holIsDigit rr.1 rr.2 hr.symm
      rw [toNumRw rr.1 hP]
  | case11 str loc h1 h2 h3 h4 =>
      conv_lhs => rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left rfl]
      conv_rhs => rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_left rfl]
  | case12 str loc h1 h2 h3 h4 h5 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left rfl]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left rfl]
  | case13 c str loc h1 h2 h3 h4 h5 h6 h7 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_left h7]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_left h7]
  | case14 c str loc h1 h2 h3 h4 h5 h6 h7 h8 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_left h8]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_left h8]
  | case15 c str loc h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_left h9]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_left h9]
  | case16 c str loc tl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_left h10, h11]
        dsimp only
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_left h10, h11]
        dsimp only
  | case17 c str loc tl h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 rest' loc' hsc ih =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_left h10, hsc]
        dsimp only
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_left h10, hsc]
        dsimp only
      exact ih
  | case18 str loc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_left rfl]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_left rfl]
  | case19 c str loc h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      conv_lhs =>
        rw [nextSymHOL, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11]
      conv_rhs =>
        rw [nextSymAlt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_right h6,
          ite_eq_right h7, ite_eq_right h8, ite_eq_right h9, ite_eq_right h10, ite_eq_right h11]

end Flapjack.CakeParser.LexerImpl