module

public import Flapjack.CakeParser.PegComplete.Completeness.Leaves
public import Flapjack.CakeParser.PegComplete.Completeness.TypeCases
public import Flapjack.CakeParser.PegComplete.Completeness.LinfixCases
public import Flapjack.CakeParser.PegComplete.Completeness.FixedCases
public import Flapjack.CakeParser.PegComplete.Completeness.SpineCases
public import Flapjack.CakeParser.PegComplete.Completeness.OptionalCases
public import Flapjack.CakeParser.PegComplete.Completeness.TokenChoiceCases
public import Flapjack.CakeParser.PegComplete.Completeness.TypeChoiceCases
public import Flapjack.CakeParser.PegComplete.Completeness.RemainingFixedCases
public import Flapjack.CakeParser.PegComplete.Completeness.TypeLinkCases
public import Flapjack.CakeParser.PegComplete.Completeness.BaseCases
public import Flapjack.CakeParser.PegComplete.Completeness.ListCases
public import Flapjack.CakeParser.PegComplete.Completeness.DecChoiceCases
public import Flapjack.CakeParser.PegComplete.Completeness.PatternCases
public import Flapjack.CakeParser.PegComplete.Completeness.ExpressionCases
public import Flapjack.CakeParser.PegComplete.Completeness.EbaseCase

@[expose] public section

/-! Assembly of the `completeness` theorem of `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem completeAt_all (pt : PT) : CompleteAt pt := by
  refine parsing_ind CompleteAt ?_ pt
  intro pt ih N pfx sfx h
  rcases h with ⟨hvalid, hhead, hdom, hstop, hfringe⟩
  obtain ⟨subs, rfl⟩ := treeHead_nt_mkNode pt N pfx
    ⟨hhead, hvalid, by simpa [CompleteTK] using hfringe⟩
  cases N with
  | nV =>
    exact complete_nV subs ih hvalid pfx sfx hstop hfringe
  | nUQTyOp =>
    exact complete_nUQTyOp subs ih hvalid pfx sfx hstop hfringe
  | nUQConstructorName =>
    exact complete_nUQConstructorName subs ih hvalid pfx sfx hstop hfringe
  | nTyvarN =>
    exact complete_nTyvarN subs ih hvalid pfx sfx hstop hfringe
  | nTypeName =>
    exact complete_nTypeName subs ih hvalid pfx sfx hstop hfringe
  | nTypeList2 =>
    exact complete_nTypeList2 subs ih hvalid pfx sfx hstop hfringe
  | nTypeList1 =>
    exact complete_nTypeList1 subs ih hvalid pfx sfx hstop hfringe
  | nTypeDec =>
    exact complete_nTypeDec subs ih hvalid pfx sfx hstop hfringe
  | nTypeAbbrevDec =>
    exact complete_nTypeAbbrevDec subs ih hvalid pfx sfx hstop hfringe
  | nType =>
    exact complete_nType subs ih hvalid pfx sfx hstop hfringe
  | nTyVarList =>
    exact complete_nTyVarList subs ih hvalid pfx sfx hstop hfringe
  | nTyOp =>
    exact complete_nTyOp subs ih hvalid pfx sfx hstop hfringe
  | nTopLevelDecs =>
    exact complete_nTopLevelDecs subs ih hvalid pfx sfx hstop hfringe
  | nTbaseList =>
    exact complete_nTbaseList subs ih hvalid pfx sfx hstop hfringe
  | nTbase =>
    exact complete_nTbase subs ih hvalid pfx sfx hstop hfringe
  | nStructure =>
    exact complete_nStructure subs ih hvalid pfx sfx hstop hfringe
  | nStructName =>
    exact complete_nStructName subs ih hvalid pfx sfx hstop hfringe
  | nSpecLineList =>
    exact complete_nSpecLineList subs ih hvalid pfx sfx hstop hfringe
  | nSpecLine =>
    exact complete_nSpecLine subs ih hvalid pfx sfx hstop hfringe
  | nSignatureValue =>
    exact complete_nSignatureValue subs ih hvalid pfx sfx hstop hfringe
  | nRelOps =>
    exact complete_nRelOps subs ih hvalid pfx sfx hstop hfringe
  | nPtuple =>
    exact complete_nPtuple subs ih hvalid pfx sfx hstop hfringe
  | nPcons =>
    exact complete_nPcons subs ih hvalid pfx sfx hstop hfringe
  | nPbaseList1 =>
    exact complete_nPbaseList1 subs ih hvalid pfx sfx hstop hfringe
  | nPbase =>
    exact complete_nPbase subs ih hvalid pfx sfx hstop hfringe
  | nPatternList =>
    exact complete_nPatternList subs ih hvalid pfx sfx hstop hfringe
  | nPattern =>
    exact complete_nPattern subs ih hvalid pfx sfx hstop hfringe
  | nPas =>
    exact complete_nPas subs ih hvalid pfx sfx hstop hfringe
  | nPapp =>
    exact complete_nPapp subs ih hvalid pfx sfx hstop hfringe
  | nPType =>
    exact complete_nPType subs ih hvalid pfx sfx hstop hfringe
  | nPTbase =>
    exact complete_nPTbase subs ih hvalid pfx sfx hstop hfringe
  | nPEsfx =>
    exact complete_nPEsfx subs ih hvalid pfx sfx hstop hfringe
  | nPEs =>
    exact complete_nPEs subs ih hvalid pfx sfx hstop hfringe
  | nPE =>
    exact complete_nPE subs ih hvalid pfx sfx hstop hfringe
  | nPConApp =>
    exact absurd hdom (by simp [FDOM_cmlPEG])
  | nOptionalSignatureAscription =>
    exact complete_nOptionalSignatureAscription subs ih hvalid pfx sfx
      hstop hfringe
  | nOptTypEqn =>
    exact complete_nOptTypEqn subs ih hvalid pfx sfx hstop hfringe
  | nOpID =>
    exact complete_nOpID subs ih hvalid pfx sfx hstop hfringe
  | nNonETopLevelDecs =>
    exact complete_nNonETopLevelDecs subs ih hvalid pfx sfx hstop hfringe
  | nMultOps =>
    exact complete_nMultOps subs ih hvalid pfx sfx hstop hfringe
  | nListOps =>
    exact complete_nListOps subs ih hvalid pfx sfx hstop hfringe
  | nLetDecs =>
    exact complete_nLetDecs subs ih hvalid pfx sfx hstop hfringe
  | nLetDec =>
    exact complete_nLetDec subs ih hvalid pfx sfx hstop hfringe
  | nFQV =>
    exact complete_nFQV subs ih hvalid pfx sfx hstop hfringe
  | nFDecl =>
    exact complete_nFDecl subs ih hvalid pfx sfx hstop hfringe
  | nEtyped =>
    exact complete_nEtyped subs ih hvalid pfx sfx hstop hfringe
  | nEtuple =>
    exact absurd hdom (by simp [FDOM_cmlPEG])
  | nEseq =>
    exact complete_nEseq subs ih hvalid pfx sfx hstop hfringe
  | nErel =>
    exact complete_nErel subs ih hvalid pfx sfx hstop hfringe
  | nEmult =>
    exact complete_nEmult subs ih hvalid pfx sfx hstop hfringe
  | nElogicOR =>
    exact complete_nElogicOR subs ih hvalid pfx sfx hstop hfringe
  | nElogicAND =>
    exact complete_nElogicAND subs ih hvalid pfx sfx hstop hfringe
  | nEliteral =>
    exact complete_nEliteral subs ih hvalid pfx sfx hstop hfringe
  | nElistop =>
    exact complete_nElistop subs ih hvalid pfx sfx hstop hfringe
  | nElist2 =>
    exact absurd hdom (by simp [FDOM_cmlPEG])
  | nElist1 =>
    exact complete_nElist1 subs ih hvalid pfx sfx hstop hfringe
  | nEhandle =>
    exact complete_nEhandle subs ih hvalid pfx sfx hstop hfringe
  | nEcomp =>
    exact complete_nEcomp subs ih hvalid pfx sfx hstop hfringe
  | nEbefore =>
    exact complete_nEbefore subs ih hvalid pfx sfx hstop hfringe
  | nEbase =>
    exact complete_nEbase subs ih hvalid pfx sfx hstop hfringe
  | nEapp =>
    exact complete_nEapp subs ih hvalid pfx sfx hstop hfringe
  | nEadd =>
    exact complete_nEadd subs ih hvalid pfx sfx hstop hfringe
  | nE =>
    exact complete_nE subs ih hvalid pfx sfx hstop hfringe
  | nDtypeDecls =>
    exact absurd hdom (by simp [FDOM_cmlPEG])
  | nDtypeDecl =>
    exact complete_nDtypeDecl subs ih hvalid pfx sfx hstop hfringe
  | nDtypeCons =>
    exact absurd hdom (by simp [FDOM_cmlPEG])
  | nDecls =>
    exact complete_nDecls subs ih hvalid pfx sfx hstop hfringe
  | nDecl =>
    exact complete_nDecl subs ih hvalid pfx sfx hstop hfringe
  | nDconstructor =>
    exact complete_nDconstructor subs ih hvalid pfx sfx hstop hfringe
  | nDType =>
    exact complete_nDType subs ih hvalid pfx sfx hstop hfringe
  | nConstructorName =>
    exact complete_nConstructorName subs ih hvalid pfx sfx hstop hfringe
  | nCompOps =>
    exact complete_nCompOps subs ih hvalid pfx sfx hstop hfringe
  | nAndFDecls =>
    exact complete_nAndFDecls subs ih hvalid pfx sfx hstop hfringe
  | nAddOps =>
    exact complete_nAddOps subs ih hvalid pfx sfx hstop hfringe

/-- Original `completeness` (`pegCompleteScript.sml:2089`): every valid parse
    tree of a reachable nonterminal, whose fringe is the token image of `pfx`,
    is accepted by `cmlPEG` with `sfx` left over.  Length note: HOL is 1477
    lines across the `completeness` proof (lines 2089-3565); the Lean case
    lemmas and shared helper modules total 14393 lines across all
    `Completeness/*.lean` files (12362), the shared CompletenessBasic module
    (141), the reused PappComplete/DtypeComplete/EappComplete/LinfixComplete
    modules (1385), and the shared PegExt helpers (505), plus this assembly
    file (206), 14599 lines total, about 9.9x and disclosed per Q27. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "completeness"]
theorem completeness (pt : PT) (N : Nonterminal)
    (pfx sfx : List (Token × Locs))
    (h : validLptree cmlG pt ∧ treeHead pt = .nt (mkNT N) ∧
      mkNT N ∈ cmlPEG.rules.dom ∧
      (sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) ∧
      realFringe pt = pfx.map CompleteTK) :
    ∃ eo : Option (Locs × List HolChar),
      PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
        (.success sfx [pt] eo) :=
  completeAt_all pt N pfx sfx h

end Flapjack.CakeParser
