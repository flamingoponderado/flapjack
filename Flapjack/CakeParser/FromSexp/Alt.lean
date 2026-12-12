module

public import Flapjack.CakeParser.FromSexp
public import Flapjack.CakeParser.FromSexp.SexpLemmas
public import Flapjack.HolRef

@[expose] public section

/-!
# HOL's alternative decoders and their agreement with the source decoders

`fromSexpScript.sml` defines a second, non-monadic family of decoders
(`sexptype_alt`, `sexppat_alt`, `sexpexp_alt`, `sexpdec_alt`, each mutually
recursive with its `_list` companion) that strip the constructor first and then
dispatch on the symbol. The `*_alt_intro` theorems prove each pair agrees with
the monadic source decoder, which is what the HOL proofs use downstream.

HOL's clauses read `case dstrip_sexp s of SOME (nm,args) => if nm = "Atvar" ∧
LENGTH args = 1 then …`. A proper argument list of length one or two is exactly
the concrete S-expression shape tested below, so the alternative decoders are
rendered structurally — the same rendering `sexptype_def` already uses for
`decodeType` — rather than through `stripConstructor` and `LENGTH`/`EL`. That
makes every clause definitional, so the agreement theorems are structural
inductions.
-/

namespace Flapjack.CakeParser.FromSexp
open Flapjack.CakeParser.Sexp Flapjack.Basis.Pure.MlString
open Flapjack.AstHOL Flapjack.NamespaceHOL

mutual
/-- Exact HOL `sexptype_alt_def` (`fromSexpScript.sml:468-492`, first conjunct):
the alternative type decoder, which strips the constructor and then dispatches
on the symbol and the argument count. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexptype_alt_def"]
def decodeTypeAlt : Sexp → Option AstT
  | .cons (.sym name) (.cons a (.sym terminator)) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Atvar" then (destString a).map AstT.atvar
    else if name == asciiChars "Attup" then (decodeTypeAltList a).map AstT.attup
    else none
  | .cons (.sym name) (.cons a (.cons b (.sym terminator))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Atfun" then do
      some (.atfun (← decodeTypeAlt a) (← decodeTypeAlt b))
    else if name == asciiChars "Atapp" then do
      some (.atapp (← decodeTypeAltList a) (← decodeId destString b))
    else none
  | _ => none
termination_by sexp => sizeOf sexp

/-- Exact HOL `sexptype_alt_def` (second conjunct): the alternative list decoder,
structural on the S-expression. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexptype_alt_def"]
def decodeTypeAltList : Sexp → Option (List AstT)
  | .cons head tail => do some ((← decodeTypeAlt head) :: (← decodeTypeAltList tail))
  | .sym name => if name == asciiChars "nil" then some [] else none
  | _ => none
termination_by sexp => sizeOf sexp
end

/-- The source type-list decoder is HOL's generic `sexplist sexptype`. -/
theorem decodeTypeList_eq_decodeList (s : Sexp) :
    decodeTypeList s = decodeList decodeType s := by
  induction s using Sexp.rec with
  | sym name => simp [decodeTypeList, decodeList]
  | num n => simp [decodeTypeList, decodeList]
  | str data => simp [decodeTypeList, decodeList]
  | cons head tail _ih ih_tail =>
    simp only [decodeTypeList, decodeList]
    rw [ih_tail]

/-- HOL `sexptype_alt_intro`, first conjunct: the alternative decoder agrees
with the source decoder. -/
theorem decodeTypeAlt_eq_decodeType (s : Sexp) : decodeType s = decodeTypeAlt s := by
  induction s using decodeTypeAlt.induct
      (motive2 := fun x => decodeTypeAltList x = decodeTypeList x) with
  | case1 name a terminator hterm =>
    simp [decodeType, decodeTypeAlt, hterm]
  | case2 name a terminator h1 h2 =>
    simp [decodeType, decodeTypeAlt, h1, h2]
  | case3 name a terminator h1 h2 h3 ih =>
    simp [decodeType, decodeTypeAlt, h1, h2, h3, ih]
  | case4 name a terminator h1 h2 h3 =>
    simp [decodeType, decodeTypeAlt, h1, h2, h3]
  | case5 name a b terminator hterm =>
    simp [decodeType, decodeTypeAlt, hterm]
  | case6 name a b terminator h1 h2 ih1 ih2 =>
    simp [decodeType, decodeTypeAlt, h1, h2, ih1, ih2]
  | case7 name a b terminator h1 h2 h3 ih =>
    simp [decodeType, decodeTypeAlt, h1, h2, h3, ih]
  | case8 name a b terminator h1 h2 h3 =>
    simp [decodeType, decodeTypeAlt, h1, h2, h3]
  | case9 x h1 h2 => simp [decodeType, decodeTypeAlt]
  | case10 head tail ih1 ih2 =>
    simp only [decodeTypeAltList, decodeTypeList]
    rw [ih1, ih2]
  | case11 name h => simp [decodeTypeAltList, decodeTypeList, h]
  | case12 name h => simp [decodeTypeAltList, decodeTypeList, h]
  | case13 x h1 h2 => simp [decodeTypeAltList, decodeTypeList]

/-- The two type-list decoders agree. -/
theorem decodeTypeAltList_eq_decodeTypeList (s : Sexp) :
    decodeTypeAltList s = decodeTypeList s := by
  induction s using Sexp.rec with
  | sym name => simp [decodeTypeAltList, decodeTypeList]
  | num n => simp [decodeTypeAltList, decodeTypeList]
  | str data => simp [decodeTypeAltList, decodeTypeList]
  | cons head tail _ih ih_tail =>
    simp only [decodeTypeAltList, decodeTypeList]
    rw [decodeTypeAlt_eq_decodeType head, ih_tail]

/-- HOL `sexptype_alt_intro`, second conjunct: the alternative list decoder is
HOL's `sexplist sexptype`. -/
theorem decodeTypeAltList_eq_decodeList (s : Sexp) :
    decodeTypeAltList s = decodeList decodeType s := by
  rw [decodeTypeAltList_eq_decodeTypeList, decodeTypeList_eq_decodeList]

/-- HOL `sexptype_alt_intro`: both alternative decoders agree with the source
decoders. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexptype_alt_intro"]
theorem sexptype_alt_intro :
    (∀ s, decodeType s = decodeTypeAlt s) ∧
      ∀ s, decodeTypeAltList s = decodeList decodeType s :=
  ⟨decodeTypeAlt_eq_decodeType, decodeTypeAltList_eq_decodeList⟩

/-- HOL `sexptype_alt_intro1`: the function-level form of the agreement. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexptype_alt_intro1"]
theorem sexptype_alt_intro1 :
    decodeType = decodeTypeAlt ∧ decodeList decodeType = decodeTypeAltList := by
  constructor
  · funext s
    exact decodeTypeAlt_eq_decodeType s
  · funext s
    exact (decodeTypeAltList_eq_decodeList s).symm

mutual
/-- Exact HOL `sexppat_alt_def` (`fromSexpScript.sml:597-623`, first conjunct):
the alternative pattern decoder, which first tries a string (a variable pattern)
and then strips the constructor and dispatches on the symbol and the argument
count. The `Ptannot` clause calls the alternative *type* decoder, exactly as
HOL's `sexptype_alt (EL 1 args)` does. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexppat_alt_def"]
def decodePatternAlt : Sexp → Option Pat
  | .str bytes => (destString (.str bytes)).map Pat.pvar
  | .cons (.sym name) (.sym terminator) =>
    if name == asciiChars "Pany" && terminator == asciiChars "nil" then some .pany else none
  | .cons (.sym name) (.cons a (.sym terminator)) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Plit" then (decodeLiteral a).map Pat.plit
    else if name == asciiChars "Pref" then (decodePatternAlt a).map Pat.pref
    else none
  | .cons (.sym name) (.cons a (.cons b (.sym terminator))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Pcon" then do
      some (.pcon (← decodeOption (decodeId destString) a) (← decodePatternAltList b))
    else if name == asciiChars "Pas" then do
      some (.pas (← decodePatternAlt a) (← destString b))
    else if name == asciiChars "Ptannot" then do
      some (.ptannot (← decodePatternAlt a) (← decodeTypeAlt b))
    else none
  | _ => none
termination_by sexp => sizeOf sexp

/-- Exact HOL `sexppat_alt_def` (second conjunct): the alternative pattern-list
decoder, structural on the S-expression. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexppat_alt_def"]
def decodePatternAltList : Sexp → Option (List Pat)
  | .cons head tail => do some ((← decodePatternAlt head) :: (← decodePatternAltList tail))
  | .sym name => if name == asciiChars "nil" then some [] else none
  | _ => none
termination_by sexp => sizeOf sexp
end

/-- The source pattern-list decoder is HOL's generic `sexplist sexppat`. -/
theorem decodePatternList_eq_decodeList (s : Sexp) :
    decodePatternList s = decodeList decodePattern s := by
  induction s using Sexp.rec with
  | sym name => simp [decodePatternList, decodeList]
  | num n => simp [decodePatternList, decodeList]
  | str data => simp [decodePatternList, decodeList]
  | cons head tail _ih ih_tail =>
    simp only [decodePatternList, decodeList]
    rw [ih_tail]

/-- HOL `sexppat_alt_intro`, first conjunct: the alternative pattern decoder
agrees with the source decoder. -/
theorem decodePatternAlt_eq_decodePattern (s : Sexp) :
    decodePattern s = decodePatternAlt s := by
  induction s using decodePatternAlt.induct
      (motive2 := fun x => decodePatternAltList x = decodePatternList x) with
  | case1 bytes => simp [decodePattern, decodePatternAlt]
  | case2 name terminator h => simp [decodePattern, decodePatternAlt, h]
  | case3 name terminator h => simp [decodePattern, decodePatternAlt, h]
  | case4 name a terminator h => simp [decodePattern, decodePatternAlt, h]
  | case5 name a terminator h1 h2 => simp [decodePattern, decodePatternAlt, h1, h2]
  | case6 name a terminator h1 h2 h3 ih =>
    simp [decodePattern, decodePatternAlt, h1, h2, h3, ih]
  | case7 name a terminator h1 h2 h3 =>
    simp [decodePattern, decodePatternAlt, h1, h2, h3]
  | case8 name a b terminator h => simp [decodePattern, decodePatternAlt, h]
  | case9 name a b terminator h1 h2 ih =>
    simp [decodePattern, decodePatternAlt, h1, h2, ih]
  | case10 name a b terminator h1 h2 h3 ih =>
    simp [decodePattern, decodePatternAlt, h1, h2, h3, ih]
  | case11 name a b terminator h1 h2 h3 h4 ih =>
    simp [decodePattern, decodePatternAlt, h1, h2, h3, h4, ih, decodeTypeAlt_eq_decodeType]
  | case12 name a b terminator h1 h2 h3 h4 =>
    simp [decodePattern, decodePatternAlt, h1, h2, h3, h4]
  | case13 x h1 h2 h3 h4 => simp [decodePattern, decodePatternAlt]
  | case14 head tail ih1 ih2 =>
    simp only [decodePatternAltList, decodePatternList]
    rw [ih1, ih2]
  | case15 name h => simp [decodePatternAltList, decodePatternList, h]
  | case16 name h => simp [decodePatternAltList, decodePatternList, h]
  | case17 x h1 h2 => simp [decodePatternAltList, decodePatternList]

/-- The two pattern-list decoders agree. -/
theorem decodePatternAltList_eq_decodePatternList (s : Sexp) :
    decodePatternAltList s = decodePatternList s := by
  induction s using Sexp.rec with
  | sym name => simp [decodePatternAltList, decodePatternList]
  | num n => simp [decodePatternAltList, decodePatternList]
  | str data => simp [decodePatternAltList, decodePatternList]
  | cons head tail _ih ih_tail =>
    simp only [decodePatternAltList, decodePatternList]
    rw [decodePatternAlt_eq_decodePattern head, ih_tail]

/-- HOL `sexppat_alt_intro`, second conjunct: the alternative pattern-list
decoder is HOL's `sexplist sexppat`. -/
theorem decodePatternAltList_eq_decodeList (s : Sexp) :
    decodePatternAltList s = decodeList decodePattern s := by
  rw [decodePatternAltList_eq_decodePatternList, decodePatternList_eq_decodeList]

/-- HOL `sexppat_alt_intro`: both alternative pattern decoders agree with the
source decoders. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexppat_alt_intro"]
theorem sexppat_alt_intro :
    (∀ s, decodePattern s = decodePatternAlt s) ∧
      ∀ s, decodePatternAltList s = decodeList decodePattern s :=
  ⟨decodePatternAlt_eq_decodePattern, decodePatternAltList_eq_decodeList⟩

/-- HOL `sexppat_alt_intro1`: the function-level form of the agreement. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexppat_alt_intro1"]
theorem sexppat_alt_intro1 :
    decodePattern = decodePatternAlt ∧ decodeList decodePattern = decodePatternAltList := by
  constructor
  · funext s
    exact decodePatternAlt_eq_decodePattern s
  · funext s
    exact (decodePatternAltList_eq_decodeList s).symm

mutual
/-- Exact HOL `sexpexp_alt_def` (`fromSexpScript.sml:884-1003`, first conjunct):
the alternative expression decoder, which strips the constructor and dispatches
on the symbol and the argument count. The `Tannot` clause calls the alternative
type decoder, exactly as HOL's `sexptype_alt (EL 1 args)` does, and
`Handle`/`Mat` decode the clause list with `decodeClausesAlt`. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_def"]
def decodeExpAlt : Sexp → Option Exp
  | .cons (.sym name) (.cons a (.sym terminator)) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Raise" then (decodeExpAlt a).map Exp.raise
    else if name == asciiChars "Lit" then (decodeLiteral a).map Exp.lit
    else if name == asciiChars "Var" then (decodeId destString a).map Exp.var
    else none
  | .cons (.sym name) (.cons a (.cons b (.sym terminator))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Handle" then do
      some (.handle (← decodeExpAlt a) (← decodeClausesAlt b))
    else if name == asciiChars "Con" then do
      some (.con (← decodeOption (decodeId destString) a) (← decodeExpAltList b))
    else if name == asciiChars "Fun" then do some (.fn (← destString a) (← decodeExpAlt b))
    else if name == asciiChars "App" then do
      some (.app (← decodeOp a) (← decodeExpAltList b))
    else if name == asciiChars "Mat" then do
      some (.mat (← decodeExpAlt a) (← decodeClausesAlt b))
    else if name == asciiChars "Letrec" then do
      some (.letrec (← decodeFunctionsAlt a) (← decodeExpAlt b))
    else if name == asciiChars "Tannot" then do
      some (.tannot (← decodeExpAlt a) (← decodeTypeAlt b))
    else if name == asciiChars "Lannot" then do
      some (.lannot (← decodeExpAlt a) (← decodeLoc b))
    else none
  | .cons (.sym name) (.cons a (.cons b (.cons c (.sym terminator)))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Log" then do
      some (.log (← decodeLog a) (← decodeExpAlt b) (← decodeExpAlt c))
    else if name == asciiChars "If" then do
      some (.if_ (← decodeExpAlt a) (← decodeExpAlt b) (← decodeExpAlt c))
    else if name == asciiChars "Let" then do
      some (.let_ (← decodeOption destString a) (← decodeExpAlt b) (← decodeExpAlt c))
    else none
  | _ => none
termination_by sexp => sizeOf sexp

/-- Exact HOL `sexpexp_alt_def` (second conjunct): the alternative expression-list
decoder, structural on the S-expression. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_def"]
def decodeExpAltList : Sexp → Option (List Exp)
  | .cons head tail => do some ((← decodeExpAlt head) :: (← decodeExpAltList tail))
  | .sym name => if name == asciiChars "nil" then some [] else none
  | _ => none
termination_by sexp => sizeOf sexp

/-- Exact HOL `sexpexp_alt_def` (third conjunct, HOL's `sexppes`): the clause
list decoder, with HOL's `sexppatexp` inlined as the pair pattern, exactly as
the source-side `decodeClauses` inlines it. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_def"]
def decodeClausesAlt : Sexp → Option (List (Pat × Exp))
  | .cons (.cons pat body) tail => do
    some ((← decodePatternAlt pat, ← decodeExpAlt body) :: (← decodeClausesAlt tail))
  | .sym name => if name == asciiChars "nil" then some [] else none
  | _ => none
termination_by sexp => sizeOf sexp

/-- Exact HOL `sexpexp_alt_def` (fourth conjunct, HOL's `sexpfuns`): the
function list decoder, with HOL's `sexpfun` inlined as the triple pattern. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_def"]
def decodeFunctionsAlt : Sexp → Option (List (MlString × MlString × Exp))
  | .cons (.cons name (.cons arg body)) tail => do
    some ((← destString name, ← destString arg, ← decodeExpAlt body) ::
      (← decodeFunctionsAlt tail))
  | .sym name => if name == asciiChars "nil" then some [] else none
  | _ => none
termination_by sexp => sizeOf sexp
end

/-- Exact HOL `sexpexp_alt_def` (fifth conjunct, HOL's `sexppatexp`): the
pattern/expression pair decoder used by `sexppes`. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_def"]
def decodePatExpAlt : Sexp → Option (Pat × Exp)
  | .cons a d => do some ((← decodePatternAlt a), (← decodeExpAlt d))
  | _ => none

/-- Exact HOL `sexpexp_alt_def` (sixth conjunct, HOL's `sexpfun`): the function
triple decoder used by `sexpfuns`. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_def"]
def decodeFunAlt : Sexp → Option (MlString × MlString × Exp)
  | .cons a (.cons b d) => do
    some ((← destString a), (← destString b), (← decodeExpAlt d))
  | _ => none

/-- The source expression-list decoder is HOL's generic `sexplist sexpexp`. -/
theorem decodeExpList_eq_decodeList (s : Sexp) :
    decodeExpList s = decodeList decodeExp s := by
  induction s using Sexp.rec with
  | sym name => simp [decodeExpList, decodeList, exprAscii_eq_asciiChars]
  | num n => simp [decodeExpList, decodeList]
  | str data => simp [decodeExpList, decodeList]
  | cons head tail _ih ih_tail =>
    simp only [decodeExpList, decodeList]
    rw [ih_tail]

attribute [local simp] exprAscii_eq_asciiChars decodeTypeAlt_eq_decodeType
  decodePatternAlt_eq_decodePattern

/-- HOL `sexpexp_alt_intro`, first conjunct: the alternative expression decoder
agrees with the source decoder. -/
theorem decodeExpAlt_eq_decodeExp (s : Sexp) : decodeExp s = decodeExpAlt s := by
  induction s using decodeExpAlt.induct
      (motive2 := fun x => decodeFunctionsAlt x = decodeFunctions x)
      (motive3 := fun x => decodeExpAltList x = decodeExpList x)
      (motive4 := fun x => decodeClausesAlt x = decodeClauses x) with
  | case1 name a terminator => simp [decodeExp, decodeExpAlt, *]
  | case2 name a terminator => simp [decodeExp, decodeExpAlt, *]
  | case3 name a terminator => simp [decodeExp, decodeExpAlt, *]
  | case4 name a terminator => simp [decodeExp, decodeExpAlt, *]
  | case5 name a terminator => simp [decodeExp, decodeExpAlt, *]
  | case6 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case7 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case8 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case9 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case10 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case11 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case12 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case13 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case14 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case15 name a b terminator => simp [decodeExp, decodeExpAlt, *]
  | case16 name a b c terminator => simp [decodeExp, decodeExpAlt, *]
  | case17 name a b c terminator => simp [decodeExp, decodeExpAlt, *]
  | case18 name a b c terminator => simp [decodeExp, decodeExpAlt, *]
  | case19 name a b c terminator => simp [decodeExp, decodeExpAlt, *]
  | case20 name a b c terminator => simp [decodeExp, decodeExpAlt, *]
  | case21 x => simp [decodeExp, decodeExpAlt, *]
  | case22 name arg body tail => simp [decodeFunctionsAlt, decodeFunctions, *]
  | case23 name => simp [decodeFunctionsAlt, decodeFunctions, *]
  | case24 name => simp [decodeFunctionsAlt, decodeFunctions, *]
  | case25 x => simp [decodeFunctionsAlt, decodeFunctions, *]
  | case26 head tail => simp [decodeExpAltList, decodeExpList, *]
  | case27 name => simp [decodeExpAltList, decodeExpList, *]
  | case28 name => simp [decodeExpAltList, decodeExpList, *]
  | case29 x => simp [decodeExpAltList, decodeExpList, *]
  | case30 pat body tail => simp [decodeClausesAlt, decodeClauses, *]
  | case31 name => simp [decodeClausesAlt, decodeClauses, *]
  | case32 name => simp [decodeClausesAlt, decodeClauses, *]
  | case33 x => simp [decodeClausesAlt, decodeClauses, *]

attribute [local simp] decodeExpAlt_eq_decodeExp Option.bind_assoc

/-- The two expression-list decoders agree. -/
theorem decodeExpAltList_eq_decodeExpList (s : Sexp) :
    decodeExpAltList s = decodeExpList s := by
  induction s using Sexp.rec with
  | sym name => simp [decodeExpAltList, decodeExpList]
  | num n => simp [decodeExpAltList, decodeExpList]
  | str data => simp [decodeExpAltList, decodeExpList]
  | cons head tail _ih ih_tail =>
    simp only [decodeExpAltList, decodeExpList]
    rw [decodeExpAlt_eq_decodeExp head, ih_tail]

/-- HOL `sexpexp_alt_intro`, second conjunct: the alternative expression-list
decoder is HOL's `sexplist sexpexp`. -/
theorem decodeExpAltList_eq_decodeList (s : Sexp) :
    decodeExpAltList s = decodeList decodeExp s := by
  rw [decodeExpAltList_eq_decodeExpList, decodeExpList_eq_decodeList]

set_option linter.unusedSimpArgs false in
/-- HOL `sexpexp_alt_intro`, fifth conjunct: HOL's `sexppair sexppat sexpexp`
agrees with the alternative pair decoder `sexppatexp`. -/
theorem decodePatExpAlt_eq_decodePair (s : Sexp) :
    decodePair decodePattern decodeExp s = decodePatExpAlt s := by
  cases s with
  | cons a d => simp [decodePair, decodePatExpAlt]
  | sym name => simp [decodePair, decodePatExpAlt]
  | num n => simp [decodePair, decodePatExpAlt]
  | str data => simp [decodePair, decodePatExpAlt]

set_option linter.unusedSimpArgs false in
/-- HOL `sexpexp_alt_intro`, sixth conjunct: HOL's
`sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp)` agrees with `sexpfun`. -/
theorem decodeFunAlt_eq_decodePair (s : Sexp) :
    decodePair destString (decodePair destString decodeExp) s = decodeFunAlt s := by
  cases s with
  | cons a d =>
    cases d with
    | cons b e => simp [decodePair, decodeFunAlt]
    | sym name => simp [decodePair, decodeFunAlt]
    | num n => simp [decodePair, decodeFunAlt]
    | str data => simp [decodePair, decodeFunAlt]
  | sym name => simp [decodePair, decodeFunAlt]
  | num n => simp [decodePair, decodeFunAlt]
  | str data => simp [decodePair, decodeFunAlt]

set_option linter.unusedSimpArgs false in
/-- HOL `sexpexp_alt_intro`, third conjunct: HOL's
`sexplist (sexppair sexppat sexpexp)` agrees with `sexppes`. -/
theorem decodeClausesAlt_eq_decodeListPair (s : Sexp) :
    decodeList (decodePair decodePattern decodeExp) s = decodeClausesAlt s := by
  induction s using Sexp.rec with
  | cons head tail _ih ih_tail =>
    cases head with
    | cons pat body => simp [*, decodeList, decodePair, decodeClausesAlt]
    | sym name => simp [*, decodeList, decodePair, decodeClausesAlt]
    | num n => simp [*, decodeList, decodePair, decodeClausesAlt]
    | str data => simp [*, decodeList, decodePair, decodeClausesAlt]
  | sym name => simp [decodeList, decodePair, decodeClausesAlt]
  | num n => simp [decodeList, decodePair, decodeClausesAlt]
  | str data => simp [decodeList, decodePair, decodeClausesAlt]

set_option linter.unusedSimpArgs false in
/-- HOL `sexpexp_alt_intro`, fourth conjunct: HOL's
`sexplist (sexppair odestSEXSTR (sexppair odestSEXSTR sexpexp))` agrees with
`sexpfuns`. -/
theorem decodeFunctionsAlt_eq_decodeListPair (s : Sexp) :
    decodeList (decodePair destString (decodePair destString decodeExp)) s
      = decodeFunctionsAlt s := by
  induction s using Sexp.rec with
  | cons head tail _ih ih_tail =>
    cases head with
    | cons a d =>
      cases d with
      | cons b e => simp [*, decodeList, decodePair, decodeFunctionsAlt, decodeFunAlt_eq_decodePair]
      | sym name => simp [*, decodeList, decodePair, decodeFunctionsAlt]
      | num n => simp [*, decodeList, decodePair, decodeFunctionsAlt]
      | str data => simp [*, decodeList, decodePair, decodeFunctionsAlt]
    | sym name => simp [*, decodeList, decodePair, decodeFunctionsAlt]
    | num n => simp [*, decodeList, decodePair, decodeFunctionsAlt]
    | str data => simp [*, decodeList, decodePair, decodeFunctionsAlt]
  | sym name => simp [decodeList, decodePair, decodeFunctionsAlt]
  | num n => simp [decodeList, decodePair, decodeFunctionsAlt]
  | str data => simp [decodeList, decodePair, decodeFunctionsAlt]

/-- HOL `sexpexp_alt_intro`: all six alternative decoders agree with the source
decoders, in HOL's conjunct order. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_intro"]
theorem sexpexp_alt_intro :
    (∀ s, decodeExp s = decodeExpAlt s) ∧
      (∀ s, decodeList decodeExp s = decodeExpAltList s) ∧
      (∀ s, decodeList (decodePair decodePattern decodeExp) s = decodeClausesAlt s) ∧
      (∀ s, decodeList (decodePair destString (decodePair destString decodeExp)) s
        = decodeFunctionsAlt s) ∧
      (∀ s, decodePair decodePattern decodeExp s = decodePatExpAlt s) ∧
      (∀ s, decodePair destString (decodePair destString decodeExp) s = decodeFunAlt s) :=
  ⟨decodeExpAlt_eq_decodeExp, fun s => (decodeExpAltList_eq_decodeList s).symm,
    decodeClausesAlt_eq_decodeListPair, decodeFunctionsAlt_eq_decodeListPair,
    decodePatExpAlt_eq_decodePair, decodeFunAlt_eq_decodePair⟩

/-- HOL `sexpexp_alt_intro1`: the function-level form of the agreement. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpexp_alt_intro1"]
theorem sexpexp_alt_intro1 :
    decodeExp = decodeExpAlt ∧
      decodeList (decodePair destString (decodePair destString decodeExp))
        = decodeFunctionsAlt := by
  constructor
  · funext s
    exact decodeExpAlt_eq_decodeExp s
  · funext s
    exact decodeFunctionsAlt_eq_decodeListPair s

mutual
/-- Exact HOL `sexpdec_alt_def` (`fromSexpScript.sml:1111-1140`, first conjunct):
the alternative declaration decoder, which strips the constructor and dispatches
on the symbol and the argument count. `Dlet`/`Dletrec` decode with the
alternative pattern, expression and function decoders, `Dtabbrev` with the
alternative type decoder, and `Dmod`/`Dlocal` with `decodeDecAltList`. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpdec_alt_def"]
def decodeDecAlt : Sexp → Option Dec
  | .cons (.sym name) (.cons a (.sym terminator)) =>
    if name == asciiChars "Denv" && terminator == asciiChars "nil" then
      (destString a).map Dec.denv
    else none
  | .cons (.sym name) (.cons a (.cons b (.sym terminator))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Dletrec" then do
      some (.dletrec (← decodeLoc a) (← decodeFunctionsAlt b))
    else if name == asciiChars "Dtype" then do
      some (.dtype (← decodeLoc a) (← decodeTypeDef b))
    else if name == asciiChars "Dmod" then do
      some (.dmod (← destString a) (← decodeDecAltList b))
    else if name == asciiChars "Dlocal" then do
      some (.dlocal (← decodeDecAltList a) (← decodeDecAltList b))
    else none
  | .cons (.sym name) (.cons a (.cons b (.cons c (.sym terminator)))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Dlet" then do
      some (.dlet (← decodeLoc a) (← decodePatternAlt b) (← decodeExpAlt c))
    else if name == asciiChars "Dexn" then do
      some (.dexn (← decodeLoc a) (← destString b) (← decodeTypeList c))
    else none
  | .cons (.sym name) (.cons a (.cons b (.cons c (.cons d (.sym terminator))))) =>
    if terminator != asciiChars "nil" then none
    else if name == asciiChars "Dtabbrev" then do
      some (.dtabbrev (← decodeLoc a) (← decodeList destString b) (← destString c)
        (← decodeTypeAlt d))
    else none
  | _ => none
termination_by sexp => sizeOf sexp

/-- Exact HOL `sexpdec_alt_def` (second conjunct): the alternative declaration
list decoder, structural on the S-expression. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpdec_alt_def"]
def decodeDecAltList : Sexp → Option (List Dec)
  | .cons head tail => do some ((← decodeDecAlt head) :: (← decodeDecAltList tail))
  | .sym name => if name == asciiChars "nil" then some [] else none
  | _ => none
termination_by sexp => sizeOf sexp
end

set_option linter.unusedSimpArgs false in
/-- The source declaration-list decoder is HOL's generic `sexplist sexpdec`. -/
theorem decodeDecList_eq_decodeList (s : Sexp) :
    decodeDecList s = decodeList decodeDec s := by
  induction s using Sexp.rec with
  | sym name => simp [decodeDecList, decodeList, exprAscii_eq_asciiChars]
  | num n => simp [decodeDecList, decodeList]
  | str data => simp [decodeDecList, decodeList]
  | cons head tail _ih ih_tail =>
    simp only [decodeDecList, decodeList]
    rw [ih_tail]

/-- HOL's `sexpfuns` agrees with the source function-list decoder. -/
theorem decodeFunctionsAlt_eq_decodeFunctions (s : Sexp) :
    decodeFunctionsAlt s = decodeFunctions s := by
  induction s using Sexp.rec with
  | cons head tail _ih ih_tail =>
    cases head with
    | cons name d =>
      cases d with
      | cons arg body => simp [*, decodeFunctionsAlt, decodeFunctions]
      | sym nm => simp [*, decodeFunctionsAlt, decodeFunctions]
      | num n => simp [*, decodeFunctionsAlt, decodeFunctions]
      | str dt => simp [*, decodeFunctionsAlt, decodeFunctions]
    | sym nm => simp [*, decodeFunctionsAlt, decodeFunctions]
    | num n => simp [*, decodeFunctionsAlt, decodeFunctions]
    | str dt => simp [*, decodeFunctionsAlt, decodeFunctions]
  | sym name => simp [decodeFunctionsAlt, decodeFunctions]
  | num n => simp [decodeFunctionsAlt, decodeFunctions]
  | str data => simp [decodeFunctionsAlt, decodeFunctions]

attribute [local simp] decodeFunctionsAlt_eq_decodeFunctions

/-- HOL `sexpdec_alt_intro`, first conjunct: the alternative declaration decoder
agrees with the source decoder. -/
theorem decodeDecAlt_eq_decodeDec (s : Sexp) : decodeDec s = decodeDecAlt s := by
  induction s using decodeDecAlt.induct
      (motive2 := fun x => decodeDecAltList x = decodeDecList x) with
  | case1 name a terminator => simp [decodeDec, decodeDecAlt, *]
  | case2 name a terminator => simp [decodeDec, decodeDecAlt, *]
  | case3 name a b terminator => simp [decodeDec, decodeDecAlt, *]
  | case4 name a b terminator => simp [decodeDec, decodeDecAlt, *]
  | case5 name a b terminator => simp [decodeDec, decodeDecAlt, *]
  | case6 name a b terminator => simp [decodeDec, decodeDecAlt, *]
  | case7 name a b terminator => simp [decodeDec, decodeDecAlt, *]
  | case8 name a b terminator => simp [decodeDec, decodeDecAlt, *]
  | case9 name a b c terminator => simp [decodeDec, decodeDecAlt, *]
  | case10 name a b c terminator => simp [decodeDec, decodeDecAlt, *]
  | case11 name a b c terminator => simp [decodeDec, decodeDecAlt, *]
  | case12 name a b c terminator => simp [decodeDec, decodeDecAlt, *]
  | case13 name a b c d terminator => simp [decodeDec, decodeDecAlt, *]
  | case14 name a b c d terminator => simp [decodeDec, decodeDecAlt, *]
  | case15 name a b c d terminator => simp [decodeDec, decodeDecAlt, *]
  | case16 x => simp [decodeDec, decodeDecAlt, *]
  | case17 head tail => simp [decodeDecAltList, decodeDecList, *]
  | case18 name => simp [decodeDecAltList, decodeDecList, *]
  | case19 name => simp [decodeDecAltList, decodeDecList, *]
  | case20 x => simp [decodeDecAltList, decodeDecList, *]

/-- The two declaration-list decoders agree. -/
theorem decodeDecAltList_eq_decodeDecList (s : Sexp) :
    decodeDecAltList s = decodeDecList s := by
  induction s using Sexp.rec with
  | sym name => simp [decodeDecAltList, decodeDecList]
  | num n => simp [decodeDecAltList, decodeDecList]
  | str data => simp [decodeDecAltList, decodeDecList]
  | cons head tail _ih ih_tail =>
    simp only [decodeDecAltList, decodeDecList]
    rw [decodeDecAlt_eq_decodeDec head, ih_tail]

/-- HOL `sexpdec_alt_intro`: both alternative declaration decoders agree with the
source decoders. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpdec_alt_intro"]
theorem sexpdec_alt_intro :
    (∀ s, decodeDec s = decodeDecAlt s) ∧
      ∀ s, decodeList decodeDec s = decodeDecAltList s := by
  refine ⟨decodeDecAlt_eq_decodeDec, fun s => ?_⟩
  rw [← decodeDecList_eq_decodeList, decodeDecAltList_eq_decodeDecList]

/-- HOL `sexpdec_alt_intro1`: the function-level form of the agreement. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexpdec_alt_intro1"]
theorem sexpdec_alt_intro1 :
    decodeDec = decodeDecAlt ∧ decodeList decodeDec = decodeDecAltList := by
  constructor
  · funext s
    exact decodeDecAlt_eq_decodeDec s
  · funext s
    exact (decodeDecList_eq_decodeList s).symm.trans
      (decodeDecAltList_eq_decodeDecList s).symm

end Flapjack.CakeParser.FromSexp
