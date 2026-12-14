module

public import Flapjack.Basis.Pure.MlString

@[expose] public section

/-!
# `mlsexp`: mlstring s-expressions

Counterpart of `cakeml/basis/pure/mlsexpScript.sml`: the `sexp` and `token`
datatypes, the lexer (`read_string_aux`, `read_symbol`, `lex_aux`) and the
parser (`parse_aux`, `parse`, `fromString`).

HOL's `string` is `char list`, so the input of every lexer function is
`List HolChar`, and HOL's local `result` abbreviation `(α # string) +
(β # string)` is `Result α β`. `INL`/`INR` are `Sum.inl`/`Sum.inr`, HOL's
`STRING c rest` is `c :: rest` and `isSpace` is the reviewed `holIsSpace`.
-/

namespace Flapjack.Basis.Pure.MlSexp

open Flapjack.Basis.Pure.MlString
open Flapjack.Basis.Pure.MlString.MlString

/-- HOL `sexp = Atom mlstring | Expr (sexp list)`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "sexp"]
inductive Sexp where
  /-- HOL `Atom mlstring`. -/
  | Atom (value : MlString) : Sexp
  /-- HOL `Expr (sexp list)`. -/
  | Expr (items : List Sexp) : Sexp

/-- HOL `token = OPEN | CLOSE | SYMBOL mlstring`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "token"]
inductive Token where
  /-- HOL `OPEN`. -/
  | OPEN : Token
  /-- HOL `CLOSE`. -/
  | CLOSE : Token
  /-- HOL `SYMBOL mlstring`. -/
  | SYMBOL (value : MlString) : Token

/-- HOL's local abbreviation `(α # string) + (β # string)` (`result`), with
    HOL's `string = char list`. It is a type abbreviation, not a declaration,
    so it carries no HOL tag. -/
abbrev Result (α β : Type) := Sum (α × List HolChar) (β × List HolChar)

/-- Original `read_string_aux_def`: read a string literal, collecting its
    characters into `acc` and translating escape sequences. The two clauses are
    HOL's `[]` and `c::rest` equations, with HOL's nested `case rest of`
    kept as a `match` on the remaining characters. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_string_aux_def"]
def readStringAux : List HolChar → List HolChar → Result MlString MlString
  | [], _acc => .inl (ofString "read_string_aux: unterminated string literal", [])
  | c :: rest, acc =>
    if c = (34 : HolChar) then .inr (.implode acc.reverse, rest)
    else if c = (92 : HolChar) then
      match rest with
      | [] => readStringAux [] acc
      | e :: rest =>
        if e = (92 : HolChar) then readStringAux rest ((92 : HolChar) :: acc)
        else if e = (34 : HolChar) then readStringAux rest ((34 : HolChar) :: acc)
        else if e = (48 : HolChar) then readStringAux rest ((0 : HolChar) :: acc)
        else if e = (110 : HolChar) then readStringAux rest ((10 : HolChar) :: acc)
        else if e = (114 : HolChar) then readStringAux rest ((13 : HolChar) :: acc)
        else if e = (116 : HolChar) then readStringAux rest ((9 : HolChar) :: acc)
        else .inl (ofString "read_string_aux: unrecognised escape", rest)
    else readStringAux rest (c :: acc)

/-- Original `read_string_def`: read a string literal from the input. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_string_def"]
def readString (input : List HolChar) : Result MlString MlString :=
  readStringAux input []

/-- Original `read_string_aux_length`: a successful read leaves a suffix no
    longer than the input. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_string_aux_length"]
theorem readStringAux_length (s : MlString) (rest : List HolChar)
    (input acc : List HolChar) (h : readStringAux input acc = .inr (s, rest)) :
    rest.length ≤ input.length := by
  fun_induction readStringAux input acc with
  | case1 => simp at h
  | case2 =>
    simp only [Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [List.length_cons]
    omega
  | case3 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case4 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case5 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case6 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case7 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case8 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case9 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega
  | case10 => simp at h
  | case11 =>
    rename_i hc ih
    have := ih h
    simp only [List.length_cons]
    omega

/-- Original `read_string_length`: a successful read leaves a suffix no longer
    than the input. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_string_length"]
theorem readString_length (s : MlString) (rest input : List HolChar)
    (h : readString input = .inr (s, rest)) : rest.length ≤ input.length :=
  readStringAux_length s rest input [] h

/-- Original `read_symbol_def`: read until a closing parenthesis or a space.
    HOL's `#")" \/ isSpace c` is the Boolean `||` of the two tests. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_symbol_def"]
def readSymbol : List HolChar → List HolChar → MlString × List HolChar
  | [], acc => (.implode acc.reverse, [])
  | c :: cs, acc =>
    if c = (41 : HolChar) || holIsSpace c then (.implode acc.reverse, c :: cs)
    else readSymbol cs (c :: acc)

/-- Original `read_symbol_length`: a symbol read leaves a suffix no longer than
    the input. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_symbol_length"]
theorem readSymbol_length (s : MlString) (rest input acc : List HolChar)
    (h : readSymbol input acc = (s, rest)) : rest.length ≤ input.length := by
  induction input generalizing acc with
  | nil =>
    simp only [readSymbol, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | cons c cs ih =>
    simp only [readSymbol] at h
    split at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      simp only [List.length_cons]
      omega
    · have := ih (c :: acc) h
      simp only [List.length_cons]
      omega

/-- Original `lex_aux_def`: lex one s-expression, tracking parenthesis depth.
    HOL's termination measure `LENGTH input` is the Lean `termination_by`
    below; the two `read_*` branches recurse on the suffix those functions
    return, which their length theorems bound. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_aux_def"]
def lexAux (depth : Nat) (input : List HolChar) (acc : List Token) :
    Result MlString (List Token) :=
  match input with
  | [] =>
    if depth = 0 then .inr (acc, [])
    else .inl (ofString "lex_aux: missing closing parenthesis", [])
  | c :: cs =>
    if holIsSpace c then lexAux depth cs acc
    else if c = (40 : HolChar) then lexAux (depth + 1) cs (.OPEN :: acc)
    else if c = (41 : HolChar) then
      if depth = 0 then .inl (ofString "lex_aux: too many closing parenthesis", cs)
      else if depth = 1 then .inr (.CLOSE :: acc, cs)
      else lexAux (depth - 1) cs (.CLOSE :: acc)
    else if c = (34 : HolChar) then
      match _hstr : readString cs with
      | .inl (msg, rest) => .inl (msg, rest)
      | .inr (s, rest) =>
        if depth = 0 then .inr ([.SYMBOL s], rest)
        else lexAux depth rest (.SYMBOL s :: acc)
    else
      match _hsym : readSymbol cs [c] with
      | (s, rest) =>
        if depth = 0 then .inr ([.SYMBOL s], rest)
        else lexAux depth rest (.SYMBOL s :: acc)
termination_by input.length
decreasing_by
  all_goals
    simp_wf
  all_goals
    try omega
  all_goals
    try
      have h := readString_length _ _ _ _hstr
      omega
  all_goals
    try
      have h := readSymbol_length _ _ _ _ _hsym
      omega

/-- Original `lex_aux_length`: a successful lex leaves a suffix no longer than
    the input.

    HOL proves this in a five-line script (`ho_match_mp_tac lex_aux_ind`,
    `gvs [lex_aux_def, AllCaseEqs()]` and two `imp_res_tac` passes). Lean has no
    `gvs`, so the twelve cases of `lexAux.induct` are discharged explicitly and
    the two `readString` cases must split the dependent match on the scrutinee;
    the proof is about 18x HOL's script, disclosed beside the declaration and in
    the manifest row (Q27). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_aux_length"]
theorem lexAux_length (depth : Nat) (input : List HolChar) (acc : List Token)
    (e : List Token) (out : List HolChar)
    (h : lexAux depth input acc = .inr (e, out)) : out.length ≤ input.length := by
  induction depth, input, acc using lexAux.induct with
  | case1 acc =>
    rw [lexAux.eq_def] at h
    simp only [if_true] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | case2 depth acc hd =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hd] at h
    cases h
  | case3 depth acc c rest hsp ih =>
    rw [lexAux.eq_def] at h
    simp only [if_pos hsp] at h
    have := ih h
    simp only [List.length_cons]
    omega
  | case4 depth acc rest hsp ih =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_true] at h
    have := ih h
    simp only [List.length_cons]
    omega
  | case5 acc rest hsp h40 =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_true] at h
    cases h
  | case6 acc rest h10 hsp h40 =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_true, if_neg h10, if_true] at h
    obtain ⟨-, rfl⟩ := h
    simp only [List.length_cons]
    omega
  | case7 depth acc rest hd hd1 hsp h40 ih =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_true, if_neg hd, if_neg hd1] at h
    have := ih h
    simp only [List.length_cons]
    omega
  | case8 depth acc rest msg rest1 hstr hsp h40 h34 =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_neg h34, if_true] at h
    split at h
    · cases h
    · rename_i s' rest1' heq
      rw [heq] at hstr
      cases hstr
  | case9 acc rest s rest1 hstr hsp h40 h34 =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_neg h34, if_true] at h
    split at h
    · cases h
    · rename_i s' rest1' heq
      have hout : out = rest1' := by
        have := h
        simp only [Sum.inr.injEq, Prod.mk.injEq] at this
        exact this.2.symm
      rw [hout]
      have := readString_length s' rest1' rest heq
      simp only [List.length_cons]
      omega
  | case10 depth acc rest s rest1 hstr hd hsp h40 h34 ih =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_neg h34, if_true] at h
    split at h
    · cases h
    · rename_i s' rest1' heq
      rw [hstr] at heq
      simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [if_neg hd] at h
      have := ih h
      have := readString_length s rest1 rest hstr
      simp only [List.length_cons]
      omega
  | case11 acc c rest hsp h40 h41 h34 s rest1 hsym =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_neg h41, if_neg h34, if_true] at h
    rw [hsym] at h
    obtain ⟨-, rfl⟩ := h
    have := readSymbol_length s rest1 rest [c] hsym
    simp only [List.length_cons]
    omega
  | case12 depth acc c rest hsp h40 h41 h34 s rest1 hsym hd ih =>
    rw [lexAux.eq_def] at h
    simp only [if_neg hsp, if_neg h40, if_neg h41, if_neg h34, if_neg hd] at h
    rw [hsym] at h
    have := ih h
    have := readSymbol_length s rest1 rest [c] hsym
    simp only [List.length_cons]
    omega

/-- Strict version of `lexAux_length` for a nonempty input: a successful
    `lexAux` consumes at least the first character, so the returned suffix is no
    longer than the tail. HOL derives this from `lex_aux_length` plus the two
    `read_*_length` facts inside `lex_IMP_LENGTH_LESS`; it is stated separately
    here so that theorem needs only the two facts, not the full twelve-case
    induction. -/
private theorem lexAux_cons_length (depth : Nat) (c : HolChar) (cs : List HolChar)
    (acc : List Token) (e : List Token) (out : List HolChar)
    (h : lexAux depth (c :: cs) acc = .inr (e, out)) : out.length ≤ cs.length := by
  rw [lexAux.eq_def] at h
  simp only [] at h
  split at h
  · exact lexAux_length depth cs acc e out h
  · split at h
    · exact lexAux_length (depth + 1) cs (.OPEN :: acc) e out h
    · split at h
      · split at h
        · cases h
        · split at h
          · obtain ⟨-, rfl⟩ := h
            simp
          · exact lexAux_length (depth - 1) cs (.CLOSE :: acc) e out h
      · split at h
        · split at h
          · cases h
          · rename_i _ _ _ _ s' rest' heq
            split at h
            · obtain ⟨-, rfl⟩ := h
              exact readString_length s' out cs heq
            · have := lexAux_length depth rest' (.SYMBOL s' :: acc) e out h
              have := readString_length s' rest' cs heq
              omega
        · split at h
          · obtain ⟨-, rfl⟩ := h
            exact readSymbol_length (readSymbol cs [c]).fst (readSymbol cs [c]).snd cs [c] rfl
          · have := lexAux_length depth (readSymbol cs [c]).snd
              (.SYMBOL (readSymbol cs [c]).fst :: acc) e out h
            have := readSymbol_length (readSymbol cs [c]).fst (readSymbol cs [c]).snd cs [c] rfl
            omega

/-- Original `lex_def`: lex (at most) one s-expression from the input. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_def"]
def lex (input : List HolChar) : Result MlString (List Token) :=
  lexAux 0 input []

/-- Original `lex_IMP_LENGTH_LESS`: a successful lex either leaves a strictly
    shorter suffix or no tokens at all (the latter only for the empty input). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_IMP_LENGTH_LESS"]
theorem lex_IMP_LENGTH_LESS (input : List HolChar) (x : List Token) (rest : List HolChar)
    (h : lex input = .inr (x, rest)) : rest.length < input.length ∨ x = [] := by
  cases input with
  | nil =>
    right
    simp only [lex, lexAux.eq_def] at h
    simp only [if_true, Sum.inr.injEq, Prod.mk.injEq] at h
    obtain ⟨hx, -⟩ := h
    exact hx.symm
  | cons c cs =>
    left
    simp only [lex] at h
    have := lexAux_cons_length 0 c cs [] x rest h
    simp only [List.length_cons]
    omega

/-- Original `parse_aux_def`: build the s-expression from the reversed token
    list, keeping one list of items per open parenthesis. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_aux_def"]
def parseAux : List Token → List Sexp → List (List Sexp) → List Sexp
  | [], xs, _s => xs
  | .CLOSE :: rest, xs, s => parseAux rest [] (xs :: s)
  | .OPEN :: rest, xs, s =>
    match s with
    | [] => parseAux rest xs s
    | y :: ys => parseAux rest (Sexp.Expr xs :: y) ys
  | .SYMBOL sy :: rest, xs, s => parseAux rest (Sexp.Atom sy :: xs) s

/-- Original `parse_def`: parse (at most) one s-expression, failing exactly
    when lexing fails or the input holds no token. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_def"]
def parse (input : List HolChar) : Result MlString Sexp :=
  match lex input with
  | .inl (msg, rest) => .inl (msg, rest)
  | .inr (revToks, rest) =>
    match parseAux revToks [] [] with
    | [] => .inl (ofString "parse: empty input", rest)
    | v :: _ => .inr (v, rest)

/-- Original `fromString_def`: the Basis-library entry point. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "fromString_def"]
def fromString (input : MlString) : Option Sexp :=
  match parse (explode input) with
  | .inl _ => none
  | .inr (se, _) => some se

/-- Original `parse_space`: a leading newline does not change the parse. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_space"]
theorem parse_space (xs : List HolChar) : parse ((10 : HolChar) :: xs) = parse xs := by
  simp [parse, lex, lexAux, holIsSpace]

end Flapjack.Basis.Pure.MlSexp
