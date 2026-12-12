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

end Flapjack.CakeParser.FromSexp
