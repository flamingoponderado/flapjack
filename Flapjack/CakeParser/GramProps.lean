module

public import Flapjack.CakeParser.CmlPegProps

@[expose] public section

namespace Flapjack.CakeParser

open Flapjack.Misc.Location
open Flapjack.Misc.Peg
open Flapjack.Misc.Grammar

/-- Original `cmlG_FDOM` (`gramPropsScript.sml:133`): the grammar's rule keys,
    computed from the `FEMPTY |++ [...]` table.  HOL's `FDOM` is the reviewed
    `HolFiniteMapExact.dom`; the literal lists the keys in the table's order. -/
@[hol "cakeml/semantics/proofs/gramPropsScript.sml" "cmlG_FDOM"]
theorem cmlG_FDOM :
    cmlG.rules.dom =
      {mkNT .nNonETopLevelDecs, mkNT .nTopLevelDecs, mkNT .nStructure,
        mkNT .nDecls, mkNT .nDecl, mkNT .nOptionalSignatureAscription,
        mkNT .nSignatureValue, mkNT .nSpecLineList, mkNT .nOptTypEqn,
        mkNT .nSpecLine, mkNT .nStructName, mkNT .nPEs, mkNT .nPEsfx, mkNT .nPE,
        mkNT .nPbaseList1, mkNT .nPatternList, mkNT .nPtuple, mkNT .nPattern,
        mkNT .nPas, mkNT .nPcons, mkNT .nPapp, mkNT .nPConApp, mkNT .nPbase,
        mkNT .nLetDecs, mkNT .nLetDec, mkNT .nAndFDecls, mkNT .nFDecl, mkNT .nE,
        mkNT .nEhandle, mkNT .nElogicOR, mkNT .nElogicAND, mkNT .nEtyped,
        mkNT .nEbefore, mkNT .nEcomp, mkNT .nErel, mkNT .nElistop, mkNT .nEadd,
        mkNT .nEmult, mkNT .nListOps, mkNT .nCompOps, mkNT .nRelOps,
        mkNT .nAddOps, mkNT .nMultOps, mkNT .nEapp, mkNT .nElist1,
        mkNT .nElist2, mkNT .nEtuple, mkNT .nEseq, mkNT .nEbase,
        mkNT .nEliteral, mkNT .nOpID, mkNT .nFQV, mkNT .nV,
        mkNT .nConstructorName, mkNT .nUQConstructorName, mkNT .nTypeAbbrevDec,
        mkNT .nTypeDec, mkNT .nDtypeDecls, mkNT .nDtypeDecl, mkNT .nDtypeCons,
        mkNT .nDconstructor, mkNT .nTyVarList, mkNT .nTypeName, mkNT .nPTbase,
        mkNT .nTbaseList, mkNT .nType, mkNT .nPType, mkNT .nDType, mkNT .nTbase,
        mkNT .nTypeList2, mkNT .nTypeList1, mkNT .nTyOp, mkNT .nTyvarN,
        mkNT .nUQTyOp} := by
  simp only [cmlG, dom_updateListEq]
  ext key
  simp only [HolFiniteMapExact.dom, HolFiniteMapExact.empty, List.map_cons, List.map_nil,
    Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, ne_eq, List.mem_cons,
    List.not_mem_nil, not_true, false_or]
  simp

/-- Original `fringe_lengths_def` (`gramPropsScript.sml:288`): the input lengths
    a sentential form can derive.  HOL's `{LENGTH i | derives G sf (MAP TOK i)}`
    is the set of lengths of the token lists deriving `sf`. -/
@[hol "cakeml/semantics/proofs/gramPropsScript.sml" "fringe_lengths_def"]
def fringeLengths {α β : Type} (G : Grammar α β) (sf : List (Symbol α β)) : Set Nat :=
  {n | ∃ i : List α, Derives G sf (i.map Symbol.tok) ∧ n = i.length}

/-- Original `fringe_length_ptree` (`gramPropsScript.sml:293`): a valid tree
    whose fringe is the token image of `i` has `i`'s length among the fringe
    lengths of its head symbol.  HOL proves it by `ptree_ind`: the leaf answers
    with the reflexive derivation of its own token, and the node transfers the
    tree's fringe derivation from `valid_ptree_derive` to the same witness. -/
@[hol "cakeml/semantics/proofs/gramPropsScript.sml" "fringe_length_ptree"]
theorem fringe_length_ptree {α β loc : Type} (G : Grammar α β) (i : List α)
    (pt : Flapjack.Misc.Grammar.ParseTree α β loc) (hfringe : treeFringe pt = i.map Symbol.tok)
    (hv : validPtree G pt) : i.length ∈ fringeLengths G [treeHead pt] :=
  Flapjack.Misc.Grammar.ParseTree.rec
    (motive_1 := fun tree => treeFringe tree = i.map Symbol.tok → validPtree G tree →
      i.length ∈ fringeLengths G [treeHead tree])
    (motive_2 := fun ts => (∀ t : Flapjack.Misc.Grammar.ParseTree α β loc, t ∈ ts →
      treeFringe t = i.map Symbol.tok →
      validPtree G t → i.length ∈ fringeLengths G [treeHead t]) → True)
    (fun p => by
      intro hfr _
      obtain ⟨sym, l⟩ := p
      simp only [treeFringe.eq_1] at hfr
      refine ⟨i, ?_, rfl⟩
      rw [← hfr]
      exact Relation.ReflTransGen.refl)
    (fun n children ih => by
      intro hfr hv'
      rcases n with ⟨rule, l⟩
      have hder := valid_ptree_derive (.node (rule, l) children) G hv'
      simp only [treeHead, treeFringe] at hder ⊢
      refine ⟨i, ?_, rfl⟩
      simp only [treeFringe] at hfr
      rw [hfr] at hder
      exact hder)
    (fun _ => trivial)
    (fun head tail _ _ _ => trivial)
    pt hfringe hv

end Flapjack.CakeParser
