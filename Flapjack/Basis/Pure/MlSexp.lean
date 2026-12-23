module

public import Flapjack.Basis.Pure.MlString
public import Flapjack.Basis.Pure.MlString.Escape
public import Flapjack.Misc.AppList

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

/-- Strict equation for the non-escape character case of `readStringAux`. -/
private theorem readStringAux_plain (c : HolChar) (rest acc : List HolChar)
    (h34 : c ≠ 34) (h92 : c ≠ 92) :
    readStringAux (c :: rest) acc = readStringAux rest (c :: acc) := by
  rw [readStringAux.eq_def]
  simp only []
  rw [ite_eq_right h34, ite_eq_right h92]

/-- Original `read_string_aux_thm`: reading a string literal whose escaped
    characters are `xs` yields exactly `xs`.

    HOL's `STRCAT`/`CONCAT (MAP char_escaped xs)` is `((xs.map charEscaped).flatten
    ++ [34] ++ s)`. The proof splits the head character into its five
    `char_escape_seq` cases (tab, newline, backslash, quote, other) because
    `cases h : charEscapeSeq c` does not reveal which `some` it is; each escape
    branch reduces `charEscaped` to `[92, x]` and unfolds `readStringAux` through
    the backslash and escape tests, and the `none` branch uses
    `readStringAux_plain`. Q27 disclosure: HOL finishes in eight lines
    (`Induct`/`simp`/`gvs`/`rw`/`gvs`), while Lean needs about 70 because of the
    explicit `charEscapeSeq` case split and the `BitVec.ofNat` vs `OfNat.ofNat`
    literal normalisation (`BitVec.ofNat_eq_ofNat` on the induction hypothesis)
    and the `[34] ++ s`/`34 :: s` reassociation. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_string_aux_thm"]
theorem read_string_aux_thm (xs : List HolChar) (s acc : List HolChar) :
    readStringAux ((xs.map charEscaped).flatten ++ [34] ++ s) acc =
      .inr (.implode (acc.reverse ++ xs), s) := by
  induction xs generalizing acc with
  | nil =>
    rw [List.map_nil, List.flatten_nil, List.nil_append]
    rw [readStringAux.eq_def]
    simp only [List.append_nil]
    simp
  | cons c cs ih =>
    rw [List.map_cons, List.flatten_cons]
    by_cases h9 : c = 9
    · subst h9
      simp only [charEscaped, charEscapeSeq, ite_true]
      simp only [BitVec.ofNat_eq_ofNat] at ih
      simp
      simp only [readStringAux]
      simp
      rw [← List.singleton_append]
      rw [← List.append_assoc]
      rw [ih]
      simp only [List.reverse_cons, List.singleton_append, List.append_assoc]
    · by_cases h10 : c = 10
      · subst h10
        simp only [charEscaped, charEscapeSeq, ite_true]
        simp only [BitVec.ofNat_eq_ofNat] at ih
        simp
        simp only [readStringAux]
        simp
        rw [← List.singleton_append]
        rw [← List.append_assoc]
        rw [ih]
        simp only [List.reverse_cons, List.singleton_append, List.append_assoc]
      · by_cases h92 : c = 92
        · subst h92
          simp only [charEscaped, charEscapeSeq, ite_true]
          simp only [BitVec.ofNat_eq_ofNat] at ih
          simp
          simp only [readStringAux]
          simp
          rw [← List.singleton_append]
          rw [← List.append_assoc]
          rw [ih]
          simp only [List.reverse_cons, List.singleton_append, List.append_assoc]
        · by_cases h34 : c = 34
          · subst h34
            simp only [charEscaped, charEscapeSeq, ite_true]
            simp only [BitVec.ofNat_eq_ofNat] at ih
            simp
            simp only [readStringAux]
            simp
            rw [← List.singleton_append]
            rw [← List.append_assoc]
            rw [ih]
            simp only [List.reverse_cons, List.singleton_append, List.append_assoc]
          · have hnone : charEscapeSeq c = none := by
              simp only [charEscapeSeq]
              rw [ite_eq_right h9, ite_eq_right h10, ite_eq_right h92, ite_eq_right h34]
            simp only [charEscaped, hnone, List.singleton_append]
            simp only [BitVec.ofNat_eq_ofNat] at ih ⊢
            rw [List.cons_append, List.cons_append]
            rw [readStringAux_plain c _ acc h34 h92]
            rw [ih]
            simp only [List.reverse_cons, List.singleton_append, List.append_assoc]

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
    simp only [ite_true] at h
    obtain ⟨-, rfl⟩ := h
    simp
  | case2 depth acc hd =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hd] at h
    cases h
  | case3 depth acc c rest hsp ih =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_left hsp] at h
    have := ih h
    simp only [List.length_cons]
    omega
  | case4 depth acc rest hsp ih =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_true] at h
    have := ih h
    simp only [List.length_cons]
    omega
  | case5 acc rest hsp h40 =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_true] at h
    cases h
  | case6 acc rest h10 hsp h40 =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_true, ite_eq_right h10, ite_true] at h
    obtain ⟨-, rfl⟩ := h
    simp only [List.length_cons]
    omega
  | case7 depth acc rest hd hd1 hsp h40 ih =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_true, ite_eq_right hd, ite_eq_right hd1] at h
    have := ih h
    simp only [List.length_cons]
    omega
  | case8 depth acc rest msg rest1 hstr hsp h40 h34 =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_eq_right h34, ite_true] at h
    split at h
    · cases h
    · rename_i s' rest1' heq
      rw [heq] at hstr
      cases hstr
  | case9 acc rest s rest1 hstr hsp h40 h34 =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_eq_right h34, ite_true] at h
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
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_eq_right h34, ite_true] at h
    split at h
    · cases h
    · rename_i s' rest1' heq
      rw [hstr] at heq
      simp only [Sum.inr.injEq, Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      simp only [ite_eq_right hd] at h
      have := ih h
      have := readString_length s rest1 rest hstr
      simp only [List.length_cons]
      omega
  | case11 acc c rest hsp h40 h41 h34 s rest1 hsym =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_eq_right h41, ite_eq_right h34, ite_true] at h
    rw [hsym] at h
    obtain ⟨-, rfl⟩ := h
    have := readSymbol_length s rest1 rest [c] hsym
    simp only [List.length_cons]
    omega
  | case12 depth acc c rest hsp h40 h41 h34 s rest1 hsym hd ih =>
    rw [lexAux.eq_def] at h
    simp only [ite_eq_right hsp, ite_eq_right h40, ite_eq_right h41, ite_eq_right h34, ite_eq_right hd] at h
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

/-- Original `lex_aux_spaces`: leading whitespace does not change the lex.

    HOL's three-line `Induct`/`rw`/`simp [Once lex_aux_def]` script becomes an
    induction on the character list with the `lexAux` equation unfolded once
    per cons (about 4x, disclosed in the manifest row). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_aux_spaces"]
theorem lexAux_spaces (t rest : List HolChar) (ts : List Token) (depth : Nat)
    (h : ∀ c ∈ t, holIsSpace c = true) :
    lexAux depth (t ++ rest) ts = lexAux depth rest ts := by
  induction t with
  | nil => simp
  | cons c cs ih =>
    have hc := h c (by simp)
    have hcs : ∀ d ∈ cs, holIsSpace d = true := by
      intro d hd
      exact h d (by simp [hd])
    simp only [List.cons_append]
    rw [lexAux.eq_def]
    simp only []
    rw [ite_eq_left hc]
    exact ih hcs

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
    simp only [ite_true, Sum.inr.injEq, Prod.mk.injEq] at h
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

/-- Original `parse_IMP_LENGTH_LESS`: a successful parse leaves a strictly
    shorter suffix. A successful lex leaves either a shorter suffix (then the
    result follows) or no tokens (then `parse` returns `INL`, contradicting the
    hypothesis). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_IMP_LENGTH_LESS"]
theorem parse_IMP_LENGTH_LESS (input : List HolChar) (x : Sexp) (rest : List HolChar)
    (h : parse input = .inr (x, rest)) : rest.length < input.length := by
  simp only [parse] at h
  split at h
  · cases h
  · rename_i _ revToks rest' heq
    split at h
    · cases h
    · rename_i v vs hpaux
      rcases lex_IMP_LENGTH_LESS input revToks rest' heq with hlt | hnil
      · obtain ⟨-, rfl⟩ := h
        exact hlt
      · subst hnil
        simp only [parseAux] at hpaux
        cases hpaux

/-!
## Pretty printing

The `str_tree`/`pretty` datatypes and the pipeline `newlines`, `v2pretty`,
`get_size`, `get_next_size`, `annotate`, `remove_all`, `smart_remove`,
`flatten`, `str_tree_to_strs`, `is_safe_char`, `str_every`, `make_str_safe`,
`sexp2tree`, `sexp_to_app_list`, `sexp_to_string`, `sexp_to_pretty_string`,
plus the tokenizer `to_tokens`. `app_list` is the reviewed `AppList` carrier;
`strlen`, `strsub` and `escape_str` are the reviewed `MlString` operations, and
HOL's `MEM` on the character list is `List.contains`.
-/

/-- HOL `str_tree = Str mlstring | Trees (str_tree list) | GrabLine str_tree`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "str_tree"]
inductive StrTree where
  /-- HOL `Str mlstring`. -/
  | Str (value : MlString) : StrTree
  /-- HOL `Trees (str_tree list)`. -/
  | Trees (items : List StrTree) : StrTree
  /-- HOL `GrabLine str_tree`. -/
  | GrabLine (item : StrTree) : StrTree

/-- HOL `pretty = Parenthesis pretty | String mlstring | Append pretty bool
    pretty | Size num pretty`. The constructors are lowercase because
    `Pretty.String` would shadow Lean's `String` type under the dot notation;
    the tags carry the HOL names. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "pretty"]
inductive Pretty where
  /-- HOL `Parenthesis pretty`. -/
  | parenthesis (item : Pretty) : Pretty
  /-- HOL `String mlstring`. -/
  | string (value : MlString) : Pretty
  /-- HOL `Append pretty bool pretty`. -/
  | append (left : Pretty) (brk : Bool) (right : Pretty) : Pretty
  /-- HOL `Size num pretty`. -/
  | size (size : Nat) (item : Pretty) : Pretty

/-- Original `newlines_def`: join the items with newline breaks, keeping a
    single item unchanged. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "newlines_def"]
def newlines : List Pretty → Pretty
  | [] => .string (.implode [])
  | [x] => x
  | x :: xs => .append x true (newlines xs)

mutual
/-- Original `v2pretty_def`: a `str_tree` as an annotated pretty document.
    HOL's `Size 100000` for `GrabLine` and the mutual `vs2pretty` list helper
    are kept verbatim. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "v2pretty_def"]
def v2pretty : StrTree → Pretty
  | .Str s => .string s
  | .GrabLine w => .size 100000 (v2pretty w)
  | .Trees l => .parenthesis (newlines (vs2pretty l))

/-- Flapjack mutual-recursion helper for HOL's `vs2pretty`. -/
def vs2pretty : List StrTree → List Pretty
  | [] => []
  | v :: vs => v2pretty v :: vs2pretty vs
end

/-- Original `get_size_def`: the printed width of a document. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "get_size_def"]
def getSize : Pretty → Nat
  | .size n _ => n
  | .append x _ y => getSize x + getSize y + 1
  | .parenthesis x => getSize x + 2
  | _ => 0

/-- Original `get_next_size_def`: the width of the first component. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "get_next_size_def"]
def getNextSize : Pretty → Nat
  | .size n _ => n
  | .append x _ _ => getNextSize x
  | .parenthesis x => getNextSize x + 2
  | _ => 0

/-- Original `annotate_def`: attach sizes to strings and parenthesised
    documents. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "annotate_def"]
def annotate : Pretty → Pretty
  | .string s => .size (strlen s) (.string s)
  | .parenthesis b =>
    let b := annotate b
    .size (getSize b + 2) (.parenthesis b)
  | .append b1 n b2 =>
    let b1 := annotate b1
    let b2 := annotate b2
    .append b1 n b2
  | .size n b => .size n (annotate b)

/-- Original `remove_all_def`: strip every annotation and forced break. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "remove_all_def"]
def removeAll : Pretty → Pretty
  | .parenthesis v => .parenthesis (removeAll v)
  | .string v1 => .string v1
  | .append v2 _ v3 => .append (removeAll v2) false (removeAll v3)
  | .size _ v5 => removeAll v5

/-- Original `smart_remove_def`: drop annotations that still fit and decide
    the line breaks. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "smart_remove_def"]
def smartRemove (i k : Nat) : Pretty → Pretty
  | .size n b => if k + n < 70 then removeAll b else smartRemove i k b
  | .parenthesis v => .parenthesis (smartRemove (i + 1) (k + 1) v)
  | .string v1 => .string v1
  | .append v2 _b v3 =>
    let n2 := getSize v2
    let n3 := getNextSize v3
    if k + n2 + n3 < 50 then
      .append (smartRemove i k v2) false (smartRemove i (k + n2) v3)
    else
      .append (smartRemove i k v2) true (smartRemove i i v3)

/-- Original `flatten_def`: flatten a document into lines, indenting inside
    parentheses; HOL's `concat [indent; «   »]` is `concat [indent, "   "]`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "flatten_def"]
def flatten (indent : MlString) : Pretty → List MlString → List MlString
  | .size _ p, s => flatten indent p s
  | .parenthesis p, s =>
    ofString "(" :: flatten (concat [indent, ofString "   "]) p (ofString ")" :: s)
  | .string t, s => t :: s
  | .append p1 b p2, s =>
    flatten indent p1 ((if b then indent else ofString " ") :: flatten indent p2 s)

/-- Original `flatten_acc`: flattening appends to the accumulator.

    HOL proves this with `Induct`, one `flatten_def` rewrite and a `simp_tac`
    over the induction hypotheses; the Lean proof rewrites each hypothesis at
    its instantiated `indent` and closes the list arithmetic with `simp` (about
    2.8x HOL's five-line script). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "flatten_acc"]
theorem flatten_acc (x : Pretty) (indent : MlString) (s : List MlString) :
    flatten indent x s = flatten indent x [] ++ s := by
  induction x generalizing s indent with
  | size n p ih =>
    simp only [flatten]
    exact ih indent s
  | parenthesis p ih =>
    simp only [flatten]
    rw [ih (concat [indent, ofString "   "]) (ofString ")" :: s)]
    rw [ih (concat [indent, ofString "   "]) [ofString ")"]]
    simp
  | string t =>
    simp only [flatten, List.singleton_append]
  | append p1 b p2 ih1 ih2 =>
    simp only [flatten]
    rw [ih2 indent s]
    rw [ih1 indent ((if b then indent else ofString " ") :: (flatten indent p2 [] ++ s))]
    rw [ih1 indent ((if b then indent else ofString " ") :: flatten indent p2 [])]
    simp

/-- Original `str_tree_to_strs_def`: the printed lines of a tree, starting
    with a newline indent and ending with `end`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "str_tree_to_strs_def"]
def strTreeToStrs (suffix : MlString) (v : StrTree) : List MlString :=
  flatten (ofString "\n") (smartRemove 0 0 (annotate (v2pretty v))) [suffix]

/-- Original `is_safe_char_def`: a character needing no escape. HOL's Boolean
    `MEM c "()\"\000"` is `List.contains` on the four-character list. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "is_safe_char_def"]
def isSafeChar (c : HolChar) : Bool :=
  !([40, 41, 34, 0].contains c) && !holIsSpace c

/-- Original `str_every_def`: HOL's `str_every` counts down from `n`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "str_every_def"]
noncomputable def strEvery (p : HolChar → Bool) (n : Nat) (s : MlString) : Bool :=
  if n = 0 then true else p (strsub s (n - 1)) && strEvery p (n - 1) s

/-- Original `make_str_safe_def`: quote an empty string, otherwise keep it
    when every character is safe and escape it otherwise. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "make_str_safe_def"]
noncomputable def makeStrSafe (s : MlString) : MlString :=
  if s = .implode [] then .implode [34, 34]
  else if strEvery isSafeChar (strlen s) s then s else escapeStr s

/-- Original `str_every_thm`: every character below the checked length is
    accepted. HOL's `EL` is the total `holEl`, whose `Nonempty` instance is
    discharged by `BitVec`'s `Inhabited`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "str_every_thm"]
theorem str_every_thm (P : HolChar → Bool) (i : Nat) (m : MlString)
    (h : strEvery P i m = true ∧ i ≤ strlen m) :
    ∀ k, k < i → P (Flapjack.holEl k (explode m)) = true := by
  obtain ⟨h, hi⟩ := h
  induction i generalizing m with
  | zero =>
    intro k hk
    omega
  | succ i ih =>
    rw [strEvery.eq_def] at h
    rw [ite_eq_right (Nat.succ_ne_zero i)] at h
    rw [Nat.succ_sub_one] at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hp, hrec⟩ := h
    intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · exact ih m hrec (by omega) k hlt
    · simpa only [strsub] using hp

/-- Original `read_symbol_thm`: a safe character prefix followed by a
    terminating character reads back as the reversed accumulator plus the
    prefix. HOL's `EVERY is_safe_char t` is the reviewed `∀ c ∈ t` form, `HD` is
    the total `holHd` and `#")"` is `41`.

    HOL's `gvs [read_symbol_def, AllCaseEqs(), is_safe_char_def]` does the whole
    case analysis in one step; Lean unpacks `isSafeChar` (whose `MEM` is
    `List.contains` on the concrete four-character list) by hand, so the proof
    is about 4x HOL's eight-line script, disclosed in the manifest row. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "read_symbol_thm"]
theorem read_symbol_thm (t s acc : List HolChar)
    (h : (∀ c ∈ t, isSafeChar c = true) ∧
      (s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41)) :
    readSymbol (t ++ s) acc = (.implode (acc.reverse ++ t), s) := by
  obtain ⟨ht, hs⟩ := h
  induction t generalizing acc with
  | nil =>
    cases s with
    | nil => simp only [List.append_nil, readSymbol]
    | cons c cs =>
      have hd : Flapjack.holHd (c :: cs) = c := by simp only [Flapjack.holHd]
      have hc : (decide (c = 41) || holIsSpace c) = true := by
        rcases hs (by simp) with hsp | h41
        · rw [hd] at hsp
          simp [hsp]
        · rw [hd] at h41
          simp [h41]
      simp only [List.nil_append, List.append_nil, readSymbol, hc, ite_true]
  | cons c cs ih =>
    have hcs : ∀ d ∈ cs, isSafeChar d = true := fun d hd => ht d (by simp [hd])
    have hc : isSafeChar c = true := ht c (by simp)
    have hnot : (decide (c = 41) || holIsSpace c) = false := by
      simp only [isSafeChar, Bool.and_eq_true, Bool.not_eq_true'] at hc
      obtain ⟨hnm, hsp⟩ := hc
      have hne : c ≠ 41 := by
        intro h
        subst h
        simp at hnm
      rw [decide_eq_false_iff_not.mpr hne, hsp]
      rfl
    simp only [List.cons_append, readSymbol, hnot, Bool.false_eq_true, ite_false]
    rw [ih (c :: acc) hcs]
    simp only [List.reverse_cons, List.singleton_append, List.append_assoc]

/-- Original `lex_aux_make_str_safe`: a string made safe by `make_str_safe` is
    lexed as one `SYMBOL` and leaves `s` untouched. HOL's
    `STRCAT (case make_str_safe m of strlit x => x) s` is
    `(explode (makeStrSafe m)) ++ s`.

    The proof follows HOL's three `make_str_safe` branches. The empty string
    becomes `""` (two quote characters), read back by `readStringAux` directly;
    an all-safe string is read by `read_symbol_thm` after `str_every_thm`
    converts the `str_every` hypothesis into `∀ c ∈ explode m, isSafeChar c`;
    and any other string becomes `escapeStr m`, whose `explode` is
    `[34] ++ ((explode m).map charEscaped).flatten ++ [34]`, read back by
    `read_string_aux_thm`. Q27: HOL does this in about twenty script lines while
    Lean spells out the `readStringAux` unfolding, the `BitVec.ofNat` literal
    normalisation and the append reassociation, about 3x the script. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_aux_make_str_safe"]
theorem lex_aux_make_str_safe (m : MlString) (s : List HolChar) (ts : List Token) (depth : Nat)
    (h : (s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
      (depth = 0 → ts = [])) :
    lexAux depth ((explode (makeStrSafe m)) ++ s) ts =
      if depth = 0 then .inr (.SYMBOL m :: ts, s) else lexAux depth s (.SYMBOL m :: ts) := by
  obtain ⟨hs, hts⟩ := h
  rw [makeStrSafe.eq_def]
  by_cases hempty : m = .implode []
  · rw [ite_eq_left hempty]
    subst hempty
    simp only [MlString.explode_implode]
    rw [lexAux.eq_def]
    simp only [List.cons_append, List.nil_append]
    simp
    rw [ite_eq_right (by decide)]
    simp only [readString]
    rw [readStringAux.eq_def]
    simp only []
    rw [ite_eq_left (by decide)]
    simp
    by_cases hd0 : depth = 0
    · rw [ite_eq_left hd0, ite_eq_left hd0, hts hd0]
    · rw [ite_eq_right hd0, ite_eq_right hd0]
  · rw [ite_eq_right hempty]
    by_cases hsafe : strEvery isSafeChar m.strlen m = true
    · rw [ite_eq_left hsafe]
      cases m with
      | implode data =>
        have hall : ∀ x ∈ data, isSafeChar x = true := by
          intro x hx
          have hf := str_every_thm isSafeChar data.length (.implode data)
            ⟨hsafe, Nat.le_refl data.length⟩
          obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
          rw [← hkx, ← Flapjack.holEl_eq_getElem k data hk]
          exact hf k hk
        cases data with
        | nil => exact absurd rfl hempty
        | cons c cs =>
          have hc_safe : isSafeChar c = true := hall c (by simp)
          have hcs_safe : ∀ d ∈ cs, isSafeChar d = true := fun d hd => hall d (by simp [hd])
          simp only [isSafeChar, Bool.and_eq_true, Bool.not_eq_true'] at hc_safe
          obtain ⟨hnm, hsp⟩ := hc_safe
          have h40 : c ≠ 40 := by
            intro h
            subst h
            simp at hnm
          have h41 : c ≠ 41 := by
            intro h
            subst h
            simp at hnm
          have h34 : c ≠ 34 := by
            intro h
            subst h
            simp at hnm
          simp only [MlString.explode_implode]
          rw [List.cons_append, lexAux.eq_def]
          simp only []
          have hspn : ¬(holIsSpace c = true) := by
            rw [hsp]
            exact Bool.false_ne_true
          rw [ite_eq_right hspn]
          rw [ite_eq_right h40, ite_eq_right h41, ite_eq_right h34]
          rw [read_symbol_thm cs s [c] ⟨hcs_safe, hs⟩]
          simp only []
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
            List.singleton_append]
          by_cases hd0 : depth = 0
          · rw [ite_eq_left hd0, ite_eq_left hd0, hts hd0]
          · rw [ite_eq_right hd0, ite_eq_right hd0]
    · rw [ite_eq_right hsafe]
      have hq : (ofString "\"").explode = [34] := by decide
      simp only [escapeStr, MlString.explode_implode, hq]
      rw [List.cons_append, List.nil_append]
      rw [lexAux.eq_def]
      simp only []
      simp
      rw [ite_eq_right (by decide)]
      simp only [readString]
      rw [← List.singleton_append, ← BitVec.ofNat_eq_ofNat, ← List.append_assoc]
      rw [read_string_aux_thm (explode m) s []]
      simp only []
      simp
      by_cases hd0 : depth = 0
      · rw [ite_eq_left hd0, ite_eq_left hd0, hts hd0]
      · rw [ite_eq_right hd0, ite_eq_right hd0]

noncomputable section

mutual
/-- Original `sexp2tree_def`: an `Atom` becomes a safe string leaf, an `Expr`
    a parenthesised tree. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "sexp2tree_def"]
def sexp2tree : Sexp → StrTree
  | .Atom s => .Str (makeStrSafe s)
  | .Expr l => .Trees (sexp2trees l)

/-- Flapjack mutual-recursion helper for HOL's `sexp2trees`. -/
def sexp2trees : List Sexp → List StrTree
  | [] => []
  | v :: vs => sexp2tree v :: sexp2trees vs
end

mutual
/-- Original `sexp_to_app_list_def`: an s-expression as an `app_list`, with
    the reviewed `AppList` constructors. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "sexp_to_app_list_def"]
def sexpToAppList : Sexp → AppList MlString
  | .Atom s => .list [makeStrSafe s]
  | .Expr l =>
    .append (.list [ofString "("]) (.append (sexpsToAppList l) (.list [ofString ")"]))

/-- Flapjack mutual-recursion helper for HOL's `sexps_to_app_list`; HOL's
    `NULL vs` is `vs = []`. -/
def sexpsToAppList : List Sexp → AppList MlString
  | [] => .list []
  | v :: vs =>
    if vs = [] then sexpToAppList v
    else .append (sexpToAppList v) (.append (.list [ofString " "]) (sexpsToAppList vs))
end

/-- Original `sexp_to_string_def`: the compact printed form. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "sexp_to_string_def"]
def sexpToString (s : Sexp) : MlString :=
  concat (appListAppend (sexpToAppList s))

/-- Original `sexp_to_pretty_string_def`: the pretty-printed form. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "sexp_to_pretty_string_def"]
def sexpToPrettyString (s : Sexp) : MlString :=
  concat (strTreeToStrs (ofString "\n") (sexp2tree s))

end

/-- Original `to_tokens_def`: the token list of an s-expression; HOL's
    `FLAT (MAP to_tokens xs)` is `(xs.map toTokens).flatten`. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "to_tokens_def"]
def toTokens : Sexp → List Token
  | .Atom a => [.SYMBOL a]
  | .Expr xs => [.OPEN] ++ (xs.map toTokens).flatten ++ [.CLOSE]

/-- HOL's local `parse_aux_to_tokens_lemma` (auxiliary for
    `parse_aux_to_tokens_thm`): parsing the reversed token list of one
    s-expression pushes it onto the accumulator. Untagged private helper,
    mirroring the `t_walkstar_no_vars` local-form convention. The proof is the
    mutual `Sexp.rec` recursion: the `Expr` case needs the list version (the
    `motive_2` auxiliary), whose `cons` step uses the `Atom`/`Expr` hypothesis
    on the head child. -/
private theorem parseAuxToTokensLemma (x : Sexp) :
    ∀ (acc : List Sexp) (s : List (List Sexp)) (rest : List Token),
      parseAux ((toTokens x).reverse ++ rest) acc s = parseAux rest (x :: acc) s := by
  refine Sexp.rec
    (motive_1 := fun x => ∀ (acc : List Sexp) (s : List (List Sexp)) (rest : List Token),
      parseAux ((toTokens x).reverse ++ rest) acc s = parseAux rest (x :: acc) s)
    (motive_2 := fun children => ∀ (rest : List Token) (acc : List Sexp) (s : List (List Sexp)),
      parseAux (((children.map toTokens).flatten).reverse ++ rest) acc s =
        parseAux rest (children ++ acc) s)
    ?_ ?_ ?_ ?_ x
  · intro a acc s rest
    simp [toTokens, parseAux]
  · intro children hQ acc s rest
    simp only [toTokens, List.reverse_append, List.reverse_singleton]
    rw [List.append_assoc, List.append_assoc]
    rw [List.singleton_append]
    simp only [parseAux]
    have hinst := hQ ([.OPEN] ++ rest) [] (acc :: s)
    rw [hinst]
    rw [List.append_nil]
    simp only [List.singleton_append, parseAux]
  · intro rest acc s
    simp
  · intro head tail hP hQ rest acc s
    have hhc := hP (tail ++ acc) s rest
    simp only [List.map_cons, List.flatten_cons, List.reverse_append]
    rw [List.append_assoc]
    rw [hQ ((toTokens head).reverse ++ rest)]
    rw [hhc]
    rw [List.cons_append]

/-- Original `parse_aux_to_tokens_thm`: parsing the token list of one
    s-expression returns exactly that s-expression. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_aux_to_tokens_thm"]
theorem parse_aux_to_tokens_thm (x : Sexp) :
    parseAux (toTokens x).reverse [] [] = [x] := by
  have h := parseAuxToTokensLemma x [] [] []
  rw [List.append_nil] at h
  rw [h]
  simp [parseAux]

/-- Concatenating a singleton string list is that string. -/
private theorem concat_singleton (x : MlString) : concat [x] = x := by
  simp [concat]

/-- `explode ∘ concat` splits over a cons: the head string's characters
    followed by the concatenation of the tail. -/
private theorem explode_concat_cons (x : MlString) (rest : List MlString) :
    explode (concat (x :: rest)) = explode x ++ explode (concat rest) := by
  simp only [concat, List.map_cons, List.flatten_cons, MlString.explode_implode]
  rfl

/-- `explode ∘ concat` splits over a list append. -/
private theorem explode_concat_append (xs rest : List MlString) :
    explode (concat (xs ++ rest)) = explode (concat xs) ++ explode (concat rest) := by
  induction xs with
  | nil => simp [concat]
  | cons x xs ih =>
    simp only [List.cons_append, explode_concat_cons, ih, List.append_assoc]

/-- `explode ∘ concat` separates an `Append` tree's own characters from the
    characters of the list appended after it. -/
private theorem explode_concat_appendAux (A : AppList MlString) (rest : List MlString) :
    explode (concat (appendAux A rest)) =
      explode (concat (appendAux A [])) ++ explode (concat rest) := by
  induction A generalizing rest with
  | list xs =>
    simp only [appendAux, List.append_nil]
    rw [explode_concat_append]
  | append L R ihL ihR =>
    simp only [appendAux]
    rw [ihL (appendAux R rest), ihR rest, ihL (appendAux R [])]
    simp only [List.append_assoc]
  | nil =>
    simp [appendAux, concat]

/-- The reversed token list of an `Expr` is the close token, the reversed
    children and the open token. -/
private theorem toTokens_expr_reverse (items : List Sexp) :
    (toTokens (.Expr items)).reverse =
      [.CLOSE] ++ (items.map toTokens).flatten.reverse ++ [.OPEN] := by
  simp [toTokens, List.reverse_append]

/-- A string annotated by `annotate` is unchanged by `smartRemove`. -/
private theorem smartRemove_annotate_string (i k : Nat) (s : MlString) :
    smartRemove i k (annotate (.string s)) = .string s := by
  simp [annotate, smartRemove, removeAll]

/-- A string annotated by `annotate` is unchanged by `removeAll`. -/
private theorem removeAll_annotate_string (s : MlString) :
    removeAll (annotate (.string s)) = .string s := by
  simp [annotate, removeAll]

/-- `smartRemove` on an annotated `.Trees` document decides the line break. -/
private theorem smartRemove_trees (l : List StrTree) (m n : Nat) :
    smartRemove m n (annotate (v2pretty (.Trees l))) =
      if n + (getSize (annotate (newlines (vs2pretty l))) + 2) < 70 then
        .parenthesis (removeAll (annotate (newlines (vs2pretty l))))
      else .parenthesis (smartRemove (m + 1) (n + 1) (annotate (newlines (vs2pretty l)))) := by
  simp only [v2pretty, annotate, smartRemove]
  split
  · simp only [removeAll]
  · rfl

/-- `removeAll` on an annotated `.Trees` document strips the annotation. -/
private theorem removeAll_trees (l : List StrTree) :
    removeAll (annotate (v2pretty (.Trees l))) =
      .parenthesis (removeAll (annotate (newlines (vs2pretty l)))) := by
  simp only [v2pretty, annotate, removeAll]

/-- `flatten` on a parenthesised document is the open parenthesis, the
    indented body and the close parenthesis. -/
private theorem explode_flatten_parenthesis (indent : MlString) (p : Pretty) :
    explode (concat (flatten indent (.parenthesis p) [])) =
      [40] ++ (explode (concat (flatten (concat [indent, ofString "   "]) p [])) ++ [41]) := by
  rw [flatten]
  rw [explode_concat_cons]
  rw [flatten_acc]
  rw [explode_concat_append]
  rw [concat_singleton]
  have h40 : (ofString "(").explode = [40] := by decide
  have h41 : (ofString ")").explode = [41] := by decide
  rw [h40, h41]

/-- Original `lex_aux_sexp_to_list`: lexing the compact printed form of an
    s-expression yields its reversed token list. HOL's `Induct` is the mutual
    `sexp_sexp_list_ind`; Lean's `induction` rejects the nested inductive
    `Sexp`, so this is the mutual `Sexp.rec` recursion (`motive_1` is the `x`
    conjunct, `motive_2` the `xs` conjunct), with `hQ` then proved by
    `List.rec` from `hP`. `hP` does not depend on `hQ`: the recursor's
    `exprCase` takes `motive_2 items` as a local hypothesis and `consCase` takes
    `motive_1 head`. The `Atom` case reuses `lex_aux_make_str_safe`; the `Expr`
    case peels `(` (OPEN, depth + 1), applies the `xs` conjunct to the children,
    then peels `)` (CLOSE). Q27: HOL's ~40-line script becomes about 130 Lean
    lines, mostly the `explode ∘ concat` splitting lemmas and the append
    reassociations (about 3x). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_aux_sexp_to_list"]
theorem lex_aux_sexp_to_list :
    (∀ (x : Sexp) (s : List HolChar) (ts : List Token) (depth : Nat),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        (depth = 0 → ts = [])) →
      lexAux depth ((explode (concat (appListAppend (sexpToAppList x)))) ++ s) ts =
        if depth = 0 then .inr ((toTokens x).reverse ++ ts, s)
        else lexAux depth s ((toTokens x).reverse ++ ts)) ∧
    (∀ (xs : List Sexp) (s : List HolChar) (ts : List Token) (depth : Nat),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        depth ≠ 0) →
      lexAux depth ((explode (concat (appListAppend (sexpsToAppList xs)))) ++ s) ts =
        lexAux depth s (((xs.map toTokens).flatten).reverse ++ ts)) := by
  let P : Sexp → Prop := fun x =>
    ∀ (s : List HolChar) (ts : List Token) (depth : Nat),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        (depth = 0 → ts = [])) →
      lexAux depth ((explode (concat (appListAppend (sexpToAppList x)))) ++ s) ts =
        if depth = 0 then .inr ((toTokens x).reverse ++ ts, s)
        else lexAux depth s ((toTokens x).reverse ++ ts)
  let Q : List Sexp → Prop := fun xs =>
    ∀ (s : List HolChar) (ts : List Token) (depth : Nat),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        depth ≠ 0) →
      lexAux depth ((explode (concat (appListAppend (sexpsToAppList xs)))) ++ s) ts =
        lexAux depth s (((xs.map toTokens).flatten).reverse ++ ts)
  have hAtom : ∀ (m : MlString), P (.Atom m) := by
    intro m s ts depth h
    obtain ⟨hs, hts⟩ := h
    simp only [sexpToAppList, appListAppend, appendAux, List.append_nil, concat_singleton,
      toTokens]
    rw [lex_aux_make_str_safe m s ts depth ⟨hs, hts⟩]
    simp only [List.reverse_singleton, List.singleton_append]
  have hNil : Q [] := by
    intro s ts depth h
    obtain ⟨hs, hd⟩ := h
    simp only [sexpsToAppList, appListAppend, appendAux, concat,
      List.map_nil, List.flatten_nil]
    simp
  have hCons : ∀ (head : Sexp) (tail : List Sexp), P head → Q tail → Q (head :: tail) := by
    intro head tail hP hQ s ts depth h
    obtain ⟨hs, hd⟩ := h
    by_cases htail : tail = []
    · subst htail
      simp only [sexpsToAppList, ite_true]
      have hts0 : depth = 0 → ts = [] := by
        intro h0
        exact absurd h0 hd
      have h := hP s ts depth ⟨hs, hts0⟩
      rw [h]
      rw [ite_eq_right hd]
      simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
        List.append_nil]
    · simp only [sexpsToAppList, ite_eq_right htail, appListAppend, appendAux]
      rw [explode_concat_appendAux]
      simp only [List.singleton_append]
      rw [explode_concat_cons]
      have hspace : (ofString " ").explode = [32] := by decide
      rw [hspace]
      rw [List.append_assoc]
      rw [List.singleton_append]
      have hs' : (32 :: (concat (appendAux (sexpsToAppList tail) [])).explode ++ s) ≠ [] →
          holIsSpace
            (Flapjack.holHd
              (32 :: (concat (appendAux (sexpsToAppList tail) [])).explode ++ s)) = true ∨
          Flapjack.holHd
            (32 :: (concat (appendAux (sexpsToAppList tail) [])).explode ++ s) = 41 := by
        intro _
        left
        rw [List.cons_append]
        simp only [Flapjack.holHd]
        decide
      have hts0 : depth = 0 → ts = [] := by
        intro h0
        exact absurd h0 hd
      have h := hP (32 :: (concat (appendAux (sexpsToAppList tail) [])).explode ++ s) ts depth
        ⟨hs', hts0⟩
      simp only [appListAppend] at h
      rw [h]
      rw [ite_eq_right hd]
      rw [List.cons_append]
      rw [lexAux.eq_def]
      simp only []
      rw [ite_eq_left (by decide)]
      have hq := hQ s ((toTokens head).reverse ++ ts) depth ⟨hs, hd⟩
      simp only [appListAppend] at hq
      rw [hq]
      rw [List.map_cons, List.flatten_cons, List.reverse_append]
      rw [List.append_assoc]
  have hExpr : ∀ (items : List Sexp), Q items → P (.Expr items) := by
    intro items hQ s ts depth h
    obtain ⟨hs, hts⟩ := h
    simp only [sexpToAppList, appListAppend, appendAux]
    rw [List.singleton_append]
    rw [explode_concat_cons]
    rw [explode_concat_appendAux]
    simp only [List.append_nil, concat_singleton]
    have h40 : (ofString "(").explode = [40] := by decide
    have h41 : (ofString ")").explode = [41] := by decide
    rw [h40, h41]
    rw [List.singleton_append]
    rw [List.cons_append]
    rw [lexAux.eq_def]
    simp only []
    rw [ite_eq_right (by decide)]
    rw [ite_eq_left (by decide)]
    rw [List.append_assoc]
    have hs41 : ([41] ++ s) ≠ [] →
        holIsSpace (Flapjack.holHd ([41] ++ s)) = true ∨ Flapjack.holHd ([41] ++ s) = 41 := by
      intro _
      right
      rw [List.singleton_append]
      simp only [Flapjack.holHd]
    have hq := hQ ([41] ++ s) (.OPEN :: ts) (depth + 1) ⟨hs41, by omega⟩
    simp only [appListAppend] at hq
    rw [hq]
    rw [List.singleton_append]
    rw [lexAux.eq_def]
    simp only []
    rw [ite_eq_right (by decide)]
    rw [ite_eq_right (by decide)]
    rw [ite_eq_left (by decide)]
    by_cases hd0 : depth = 0
    · rw [ite_eq_right (by omega : ¬ depth + 1 = 0)]
      rw [ite_eq_left (by omega : depth + 1 = 1)]
      rw [ite_eq_left hd0]
      rw [toTokens_expr_reverse]
      simp only [List.singleton_append, List.append_assoc]
      rfl
    · rw [ite_eq_right (by omega : ¬ depth + 1 = 0)]
      rw [ite_eq_right (by omega : ¬ depth + 1 = 1)]
      rw [ite_eq_right hd0]
      rw [show depth + 1 - 1 = depth from by omega]
      rw [toTokens_expr_reverse]
      simp only [List.singleton_append, List.append_assoc]
      rfl
  have hP : ∀ x, P x := fun x =>
    Sexp.rec (motive_1 := P) (motive_2 := Q) hAtom hExpr hNil hCons x
  have hQ : ∀ xs, Q xs := by
    intro xs
    induction xs with
    | nil => exact hNil
    | cons head tail ih => exact hCons head tail (hP head) ih
  exact ⟨hP, hQ⟩

/-- Original `lex_aux_sexp2tree`: lexing the pretty-printed form of an
    s-expression yields its reversed token list.

    HOL proves this by `Induct` on the s-expression, four `simp`/`gvs` blocks
    and a shared tail for the `smart_remove` and `remove_all` variants. The
    Lean proof is the mutual `Sexp.rec`, splitting the two variants into
    separate conjuncts and reusing `lexAux_spaces` to drop the inter-item
    whitespace (about 4x, disclosed in the manifest row). -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "lex_aux_sexp2tree"]
theorem lex_aux_sexp2tree :
    (∀ (x : Sexp) (s : List HolChar) (ts : List Token) (depth m n : Nat) (indent : MlString),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        (depth = 0 → ts = []) ∧ indent ≠ ofString "" ∧
        (∀ c ∈ explode indent, holIsSpace c = true)) →
      lexAux depth ((explode (concat (flatten indent (smartRemove m n (annotate (v2pretty (
        sexp2tree x)))) []))) ++ s) ts =
        (if depth = 0 then .inr ((toTokens x).reverse ++
          ts, s) else lexAux depth s ((toTokens x).reverse ++ ts)) ∧
      lexAux depth ((explode (concat (flatten indent (removeAll (annotate (v2pretty (
        sexp2tree x)))) []))) ++ s) ts =
        (if depth = 0 then .inr ((toTokens x).reverse ++
          ts, s) else lexAux depth s ((toTokens x).reverse ++ ts))) ∧
    (∀ (xs : List Sexp) (s : List HolChar) (ts : List Token) (depth : Nat) (indent : MlString) (
      m n : Nat),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        depth ≠ 0 ∧ indent ≠ ofString "" ∧
        (∀ c ∈ explode indent, holIsSpace c = true)) →
      lexAux depth ((explode (concat (flatten indent (smartRemove m n (annotate (newlines (
        vs2pretty (sexp2trees xs))))) []))) ++ s) ts =
        lexAux depth s (((xs.map toTokens).flatten).reverse ++ ts) ∧
      lexAux depth ((explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (
        sexp2trees xs))))) []))) ++ s) ts =
        lexAux depth s (((xs.map toTokens).flatten).reverse ++ ts)) := by
  let P : Sexp → Prop := fun x =>
    ∀ (s : List HolChar) (ts : List Token) (depth m n : Nat) (indent : MlString),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        (depth = 0 → ts = []) ∧ indent ≠ ofString "" ∧
        (∀ c ∈ explode indent, holIsSpace c = true)) →
      lexAux depth ((explode (concat (flatten indent (smartRemove m n (annotate (v2pretty (
        sexp2tree x)))) []))) ++ s) ts =
        (if depth = 0 then .inr ((toTokens x).reverse ++
          ts, s) else lexAux depth s ((toTokens x).reverse ++ ts)) ∧
      lexAux depth ((explode (concat (flatten indent (removeAll (annotate (v2pretty (
        sexp2tree x)))) []))) ++ s) ts =
        (if depth = 0 then .inr ((toTokens x).reverse ++
          ts, s) else lexAux depth s ((toTokens x).reverse ++ ts))
  let Q : List Sexp → Prop := fun xs =>
    ∀ (s : List HolChar) (ts : List Token) (depth : Nat) (indent : MlString) (m n : Nat),
      ((s ≠ [] → holIsSpace (Flapjack.holHd s) = true ∨ Flapjack.holHd s = 41) ∧
        depth ≠ 0 ∧ indent ≠ ofString "" ∧
        (∀ c ∈ explode indent, holIsSpace c = true)) →
      lexAux depth ((explode (concat (flatten indent (smartRemove m n (annotate (newlines (
        vs2pretty (sexp2trees xs))))) []))) ++ s) ts =
        lexAux depth s (((xs.map toTokens).flatten).reverse ++ ts) ∧
      lexAux depth ((explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (
        sexp2trees xs))))) []))) ++ s) ts =
        lexAux depth s (((xs.map toTokens).flatten).reverse ++ ts)
  have hAtom : ∀ (m : MlString), P (.Atom m) := by
    intro m s ts depth i n indent h
    obtain ⟨hs, hts, hindent, hsp⟩ := h
    have h := lex_aux_make_str_safe m s ts depth ⟨hs, hts⟩
    constructor
    · simp only [sexp2tree, v2pretty, smartRemove_annotate_string, flatten,
        concat_singleton, toTokens, List.reverse_singleton, List.singleton_append]
      exact h
    · simp only [sexp2tree, v2pretty, removeAll_annotate_string, flatten,
        concat_singleton, toTokens, List.reverse_singleton, List.singleton_append]
      exact h
  have hNil : Q [] := by
    intro s ts depth indent i n h
    obtain ⟨hs, hd, hindent, hsp⟩ := h
    constructor
    · simp only [sexp2trees, vs2pretty, newlines, smartRemove_annotate_string, flatten,
        concat_singleton, MlString.explode_implode, List.map_nil, List.flatten_nil,
        List.reverse_nil, List.nil_append]
    · simp only [sexp2trees, vs2pretty, newlines, removeAll_annotate_string, flatten,
        concat_singleton, MlString.explode_implode, List.map_nil, List.flatten_nil,
        List.reverse_nil, List.nil_append]
  have hCons : ∀ (head : Sexp) (tail : List Sexp), P head → Q tail → Q (head :: tail) := by
    intro head tail hP hQtail s ts depth indent i n h
    obtain ⟨hs, hd, hindent, hsp⟩ := h
    cases tail with
    | nil =>
      constructor
      · simp only [sexp2trees, vs2pretty, newlines, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        have hp := (hP s ts depth i n indent ⟨hs, (fun h => absurd h hd), hindent, hsp⟩).1
        simp only [ite_eq_right hd] at hp
        exact hp
      · simp only [sexp2trees, vs2pretty, newlines, List.map_cons, List.map_nil,
          List.flatten_cons, List.flatten_nil, List.append_nil]
        have hp := (hP s ts depth i n indent ⟨hs, (fun h => absurd h hd), hindent, hsp⟩).2
        simp only [ite_eq_right hd] at hp
        exact hp
    | cons head2 tail2 =>
      have hIsp : ∀ c ∈ explode (ofString " "), holIsSpace c = true := by
        intro c hc
        have h : (ofString " ").explode = [32] := by decide
        rw [h] at hc
        simp at hc
        subst hc
        decide
      have hHdApp : ∀ (I : List HolChar) (rest : List HolChar),
          I ≠ [] → Flapjack.holHd (I ++ rest) = Flapjack.holHd I := by
        intro I rest hI
        cases I with
        | nil => exact absurd rfl hI
        | cons c cs => simp only [List.cons_append, Flapjack.holHd]
      have hexplode_ne : explode indent ≠ [] := by
        intro h
        apply hindent
        have h2 := implode_explode indent
        rw [h] at h2
        rw [← h2]
        rfl
      have hq_eq : newlines (v2pretty (sexp2tree head2) :: vs2pretty (sexp2trees tail2)) =
          newlines (vs2pretty (sexp2trees (head2 :: tail2))) := by
        simp only [sexp2trees, vs2pretty]
      have hstep : ∀ (I : List HolChar), I ≠ [] → (∀ c ∈ I, holIsSpace c = true) →
          ∀ (m' n' : Nat),
          lexAux depth ((explode (concat (flatten indent (smartRemove i n (annotate (v2pretty (
            sexp2tree head)))) [])) ++ (I ++
              explode (concat (flatten indent (smartRemove m' n' (annotate (newlines (vs2pretty (
                sexp2trees (head2 :: tail2)))))) [])))) ++ s) ts =
            lexAux depth s ((List.map toTokens tail2).flatten.reverse ++
              (toTokens head2).reverse ++ (toTokens head).reverse ++ ts) := by
        intro I hIne hIall m' n'
        have hIspace : holIsSpace (Flapjack.holHd I) = true := by
          cases I with
          | nil => exact absurd rfl hIne
          | cons c cs =>
            simp only [Flapjack.holHd]
            exact hIall c (by simp)
        rw [List.append_assoc, List.append_assoc]
        have hs' : (I ++
          (explode (concat (flatten indent (smartRemove m' n' (annotate (newlines (vs2pretty (
            sexp2trees (head2 :: tail2)))))) [])) ++ s)) ≠ [] →
            holIsSpace (Flapjack.holHd (I ++
              (explode (concat (flatten indent (smartRemove m' n' (annotate (newlines (vs2pretty (
                sexp2trees (head2 :: tail2)))))) [])) ++ s))) = true ∨
            Flapjack.holHd (I ++
              (explode (concat (flatten indent (smartRemove m' n' (annotate (newlines (vs2pretty (
                sexp2trees (head2 :: tail2)))))) [])) ++ s)) = 41 := by
          intro _
          left
          rw [hHdApp I _ hIne]
          exact hIspace
        have hp :=
          (hP (I ++
            (explode (concat (flatten indent (smartRemove m' n' (annotate (newlines (vs2pretty (
              sexp2trees (head2 :: tail2)))))) [])) ++
                s)) ts depth i n indent ⟨hs', (fun h => absurd h hd), hindent, hsp⟩).1
        simp only [ite_eq_right hd] at hp
        rw [hp]
        rw [lexAux_spaces I (explode (concat (flatten indent (smartRemove m' n' (annotate (
          newlines (vs2pretty (sexp2trees (head2 :: tail2)))))) [])) ++
            s) ((toTokens head).reverse ++ ts) depth hIall]
        have hq := (hQtail s ((toTokens head).reverse ++ ts) depth indent m' n'
          ⟨hs, hd, hindent, hsp⟩).1
        rw [hq]
        simp only [List.map_cons, List.flatten_cons, List.reverse_append, List.append_assoc]
      constructor
      · simp only [sexp2trees, vs2pretty, newlines, annotate, smartRemove]
        rw [hq_eq]
        by_cases hC : n + getSize (annotate (v2pretty (sexp2tree head))) + getNextSize (annotate (
          newlines (vs2pretty (sexp2trees (head2 :: tail2))))) < 50
        · rw [ite_eq_left hC]
          rw [flatten]
          rw [ite_eq_right (by decide)]
          rw [flatten_acc]
          rw [explode_concat_append]
          rw [explode_concat_cons]
          simp only [List.map_cons, List.flatten_cons, List.reverse_append]
          exact hstep (explode (ofString " ")) (by simp) hIsp i (n + getSize (annotate (v2pretty (
            sexp2tree head))))
        · rw [ite_eq_right hC]
          rw [flatten]
          rw [ite_eq_left (by decide)]
          rw [flatten_acc]
          rw [explode_concat_append]
          rw [explode_concat_cons]
          simp only [List.map_cons, List.flatten_cons, List.reverse_append]
          exact hstep (explode indent) hexplode_ne hsp i i
      · simp only [sexp2trees, vs2pretty, newlines, annotate, removeAll]
        rw [hq_eq]
        rw [flatten]
        rw [ite_eq_right (by decide)]
        rw [flatten_acc]
        rw [explode_concat_append]
        rw [explode_concat_cons]
        simp only [List.map_cons, List.flatten_cons, List.reverse_append]
        have hstepR : lexAux depth ((explode (concat (flatten indent (removeAll (annotate (
          v2pretty (sexp2tree head)))) [])) ++ ((explode (ofString " ")) ++
            explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (sexp2trees (
              head2 :: tail2)))))) [])))) ++ s) ts =
            lexAux depth s ((List.map toTokens tail2).flatten.reverse ++
              (toTokens head2).reverse ++ (toTokens head).reverse ++ ts) := by
          rw [List.append_assoc, List.append_assoc]
          have hs' : ((explode (ofString " ")) ++
            (explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (sexp2trees (
              head2 :: tail2)))))) [])) ++ s)) ≠ [] →
              holIsSpace (Flapjack.holHd ((explode (ofString " ")) ++
                (explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (
                  sexp2trees (head2 :: tail2)))))) [])) ++ s))) = true ∨
              Flapjack.holHd ((explode (ofString " ")) ++
                (explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (
                  sexp2trees (head2 :: tail2)))))) [])) ++ s)) = 41 := by
            intro _
            left
            rw [hHdApp (explode (ofString " ")) _ (by simp)]
            simp only [Flapjack.holHd]
            decide
          have hp :=
            (hP ((explode (ofString " ")) ++
              (explode (concat (flatten indent (removeAll (annotate (newlines (vs2pretty (
                sexp2trees (head2 :: tail2)))))) [])) ++
                  s)) ts depth i n indent ⟨hs', (fun h => absurd h hd), hindent, hsp⟩).2
          simp only [ite_eq_right hd] at hp
          rw [hp]
          rw [lexAux_spaces (explode (ofString " ")) (explode (concat (flatten indent (removeAll (
            annotate (newlines (vs2pretty (sexp2trees (head2 :: tail2)))))) [])) ++
              s) ((toTokens head).reverse ++ ts) depth hIsp]
          have hq := (hQtail s ((toTokens head).reverse ++ ts) depth indent i n
            ⟨hs, hd, hindent, hsp⟩).2
          rw [hq]
          simp only [List.map_cons, List.flatten_cons, List.reverse_append, List.append_assoc]
        exact hstepR
  have hExpr : ∀ (items : List Sexp), Q items → P (.Expr items) := by
    intro items hQ s ts depth i n indent h
    obtain ⟨hs, hts, hindent, hsp⟩ := h
    have hexp_new : explode (concat [indent, ofString "   "]) = explode indent ++ [32, 32, 32] := by
      rw [explode_concat_cons]
      rw [concat_singleton]
      have h : (ofString "   ").explode = [32, 32, 32] := by decide
      rw [h]
    have hnew : concat [indent, ofString "   "] ≠ ofString "" := by
      intro h
      have := congrArg explode h
      rw [hexp_new] at this
      have hnil : explode (ofString "") = ([] : List HolChar) := by decide
      rw [hnil] at this
      simp at this
    have hnewSpace : ∀ c ∈ explode (concat [indent, ofString "   "]), holIsSpace c = true := by
      intro c hc
      rw [hexp_new] at hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hsp c hc
      · simp at hc
        subst hc
        decide
    have hs41 : ([41] ++ s) ≠ [] →
        holIsSpace (Flapjack.holHd ([41] ++ s)) = true ∨ Flapjack.holHd ([41] ++ s) = 41 := by
      intro _
      right
      rw [List.singleton_append]
      simp only [Flapjack.holHd]
    have hclose : ∀ (acc : List Token),
        lexAux (depth + 1) ([41] ++ s) acc =
          (if depth = 0 then .inr (.CLOSE :: acc, s) else lexAux depth s (.CLOSE :: acc)) := by
      intro acc
      rw [List.singleton_append]
      rw [lexAux.eq_def]
      simp only []
      rw [ite_eq_right (by decide)]
      rw [ite_eq_right (by decide)]
      rw [ite_eq_left (by decide)]
      by_cases hd0 : depth = 0
      · rw [ite_eq_right (by omega : ¬ depth + 1 = 0)]
        rw [ite_eq_left (by omega : depth + 1 = 1)]
        simp only [ite_eq_left hd0]
      · rw [ite_eq_right (by omega : ¬ depth + 1 = 0)]
        rw [ite_eq_right (by omega : ¬ depth + 1 = 1)]
        simp only [ite_eq_right hd0]
        rw [show depth + 1 - 1 = depth from by omega]
    constructor
    · rw [sexp2tree, smartRemove_trees]
      by_cases hfit : n + (getSize (annotate (newlines (vs2pretty (sexp2trees items)))) + 2) < 70
      · rw [ite_eq_left hfit]
        rw [explode_flatten_parenthesis]
        rw [List.append_assoc, List.singleton_append, List.append_assoc]
        rw [lexAux.eq_def]
        simp only []
        rw [ite_eq_right (by decide)]
        rw [ite_eq_left (by decide)]
        have hq := hQ ([41] ++ s) (.OPEN :: ts) (depth + 1)
          (concat [indent, ofString "   "]) i n ⟨hs41, by omega, hnew, hnewSpace⟩
        rw [hq.2]
        rw [hclose]
        by_cases hd0 : depth = 0
        · simp only [ite_eq_left hd0]
          rw [toTokens_expr_reverse]
          simp only [List.singleton_append, List.append_assoc]
          rfl
        · simp only [ite_eq_right hd0]
          rw [toTokens_expr_reverse]
          simp only [List.singleton_append, List.append_assoc]
          rfl
      · rw [ite_eq_right hfit]
        rw [explode_flatten_parenthesis]
        rw [List.append_assoc, List.singleton_append, List.append_assoc]
        rw [lexAux.eq_def]
        simp only []
        rw [ite_eq_right (by decide)]
        rw [ite_eq_left (by decide)]
        have hq := hQ ([41] ++ s) (.OPEN :: ts) (depth + 1)
          (concat [indent, ofString "   "]) (i + 1) (n + 1)
          ⟨hs41, by omega, hnew, hnewSpace⟩
        rw [hq.1]
        rw [hclose]
        by_cases hd0 : depth = 0
        · simp only [ite_eq_left hd0]
          rw [toTokens_expr_reverse]
          simp only [List.singleton_append, List.append_assoc]
          rfl
        · simp only [ite_eq_right hd0]
          rw [toTokens_expr_reverse]
          simp only [List.singleton_append, List.append_assoc]
          rfl
    · rw [sexp2tree, removeAll_trees]
      rw [explode_flatten_parenthesis]
      rw [List.append_assoc, List.singleton_append, List.append_assoc]
      rw [lexAux.eq_def]
      simp only []
      rw [ite_eq_right (by decide)]
      rw [ite_eq_left (by decide)]
      have hq := hQ ([41] ++ s) (.OPEN :: ts) (depth + 1)
        (concat [indent, ofString "   "]) i n ⟨hs41, by omega, hnew, hnewSpace⟩
      rw [hq.2]
      rw [hclose]
      by_cases hd0 : depth = 0
      · simp only [ite_eq_left hd0]
        rw [toTokens_expr_reverse]
        simp only [List.singleton_append, List.append_assoc]
        rfl
      · simp only [ite_eq_right hd0]
        rw [toTokens_expr_reverse]
        simp only [List.singleton_append, List.append_assoc]
        rfl
  have hP : ∀ x, P x := fun x =>
    Sexp.rec (motive_1 := P) (motive_2 := Q) hAtom hExpr hNil hCons x
  have hQ : ∀ xs, Q xs := by
    intro xs
    induction xs with
    | nil => exact hNil
    | cons head tail ih => exact hCons head tail (hP head) ih
  exact ⟨hP, hQ⟩

/-- Original `parse_sexp_to_string`: parsing the compact printed form of an
    s-expression returns that s-expression. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_sexp_to_string"]
theorem parse_sexp_to_string (s : List HolChar) (x : Sexp)
    (hs : s ≠ [] → holIsSpace (Flapjack.holHd s) = true) :
    parse (explode (sexpToString x) ++ s) = .inr (x, s) := by
  have hlex : lex (explode (sexpToString x) ++ s) = .inr ((toTokens x).reverse, s) := by
    simp only [lex, sexpToString]
    have h := (lex_aux_sexp_to_list).1 x s [] 0
      ⟨fun h => Or.inl (hs h), fun _ => rfl⟩
    simpa using h
  simp only [parse, hlex]
  rw [parse_aux_to_tokens_thm]

/-- Original `parse_sexp_to_pretty_string`: parsing the pretty-printed form
    returns that s-expression and the trailing newline. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "parse_sexp_to_pretty_string"]
theorem parse_sexp_to_pretty_string (s : List HolChar) (x : Sexp) :
    parse (explode (sexpToPrettyString x) ++ s) =
      .inr (x, explode (ofString "\n") ++ s) := by
  have hnl : explode (ofString "\n") = [10] := by decide
  have hhd : Flapjack.holHd (explode (ofString "\n") ++ s) = 10 := by
    rw [hnl]
    simp only [List.singleton_append, Flapjack.holHd]
  have hs' : (explode (ofString "\n") ++ s) ≠ [] →
      holIsSpace (Flapjack.holHd (explode (ofString "\n") ++ s)) = true ∨
      Flapjack.holHd (explode (ofString "\n") ++ s) = 41 := by
    intro _
    left
    rw [hhd]
    decide
  have hindent : ofString "\n" ≠ ofString "" := by
    intro h
    have := congrArg explode h
    rw [hnl] at this
    have hnil : explode (ofString "") = ([] : List HolChar) := by decide
    rw [hnil] at this
    simp at this
  have hsp : ∀ c ∈ explode (ofString "\n"), holIsSpace c = true := by
    intro c hc
    rw [hnl] at hc
    simp at hc
    subst hc
    decide
  have hlex : lex (explode (sexpToPrettyString x) ++ s) =
      .inr ((toTokens x).reverse, explode (ofString "\n") ++ s) := by
    simp only [lex, sexpToPrettyString, strTreeToStrs]
    rw [flatten_acc]
    rw [explode_concat_append]
    rw [concat_singleton]
    have h := ((lex_aux_sexp2tree).1 x (explode (ofString "\n") ++ s) [] 0 0 0 (ofString "\n")
      ⟨hs', (fun _ => rfl), hindent, hsp⟩).1
    simpa using h
  simp only [parse, hlex]
  rw [parse_aux_to_tokens_thm]

/-- Original `fromString_sexp_to_string`: `fromString` of the compact printed
    form returns that s-expression. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "fromString_sexp_to_string"]
theorem fromString_sexp_to_string (x : Sexp) :
    fromString (sexpToString x) = some x := by
  simp only [fromString]
  have h := parse_sexp_to_string [] x (by simp)
  rw [List.append_nil] at h
  rw [h]

/-- Original `fromString_sexp_to_pretty_string`: `fromString` of the
    pretty-printed form returns that s-expression. -/
@[hol "cakeml/basis/pure/mlsexpScript.sml" "fromString_sexp_to_pretty_string"]
theorem fromString_sexp_to_pretty_string (x : Sexp) :
    fromString (sexpToPrettyString x) = some x := by
  simp only [fromString]
  have h := parse_sexp_to_pretty_string [] x
  rw [List.append_nil] at h
  rw [h]

end Flapjack.Basis.Pure.MlSexp
