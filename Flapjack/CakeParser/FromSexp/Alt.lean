module

public import Flapjack.CakeParser.FromSexp
public import Flapjack.CakeParser.FromSexp.SexpLemmas
public import Flapjack.HolRef

@[expose] public section

-- Public declarations below use private helpers.
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# HOL's alternative decoders and their agreement with the source decoders

`fromSexpScript.sml` defines a second, non-monadic family of decoders
(`sexptype_alt`, `sexppat_alt`, `sexpexp_alt`, `sexpdec_alt`, each mutually
recursive with its `_list` companion) that strip the constructor first and then
dispatch on the symbol. The `*_alt_intro` theorems prove each pair agrees with
the monadic source decoder, which is what the HOL proofs use downstream.

The alternative decoders recurse on the argument of a stripped constructor, so
they terminate on `sexpSize` rather than structurally; `stripConstructor_sizeLt`
supplies the decrease.
-/

namespace Flapjack.CakeParser.FromSexp
open Flapjack.CakeParser.Sexp Flapjack.Basis.Pure.MlString
open Flapjack.AstHOL Flapjack.NamespaceHOL

private def ascii (s : String) : List HolChar := (ofString s).explode

mutual
/-- Exact HOL `sexptype_alt_def` (`fromSexpScript.sml:468-492`, first conjunct):
the alternative type decoder, which strips the constructor and then dispatches
on the symbol and the argument count, exactly as HOL's `case dstrip_sexp s`
clauses do. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexptype_alt_def"]
def decodeTypeAlt : Sexp → Option AstT
  | s =>
    match _h : stripConstructor s with
    | none => none
    | some (nm, args) =>
      match args with
      | [a] =>
        if nm == ascii "Atvar" then (destString a).map AstT.atvar
        else if nm == ascii "Attup" then (decodeTypeAltList a).map AstT.attup
        else none
      | [a, b] =>
        if nm == ascii "Atfun" then do
          some (.atfun (← decodeTypeAlt a) (← decodeTypeAlt b))
        else if nm == ascii "Atapp" then do
          some (.atapp (← decodeTypeAltList a) (← decodeId destString b))
        else none
      | _ => none
termination_by s => sexpSize s
decreasing_by
  all_goals
    exact stripConstructor_sizeLt _ _ _ _h _ (by simp)

/-- Exact HOL `sexptype_alt_def` (second conjunct): the alternative list decoder,
recursing on the S-expression's own structure. -/
@[hol "cakeml/compiler/parsing/fromSexpScript.sml" "sexptype_alt_def"]
def decodeTypeAltList : Sexp → Option (List AstT)
  | .cons head tail => do some ((← decodeTypeAlt head) :: (← decodeTypeAltList tail))
  | .sym name => if name == ascii "nil" then some [] else none
  | _ => none
termination_by s => sexpSize s
decreasing_by
  all_goals
    simp only [sexpSize]
    omega
end

end Flapjack.CakeParser.FromSexp
