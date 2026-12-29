module

public import Flapjack.CakeParser.PegCmlGrammar
public import Flapjack.CakeParser.PegSimpAttr

@[expose] public section

/-! Shared rule-table lookups for the `cmlPEG` grammar.

HOL's `cmlPEGScript.sml` derives `cmlpeg_rules_applied` and `cmlPEG_exec_thm`
by simplifying the `cmlPEG` rule table once per nonterminal.  Lean has no
combined rewrite bundle, so this module states the rule bodies and proves one
lookup equation per nonterminal, matching the entries of the tagged
`cmlPEG_def`.  The equations are Flapjack infrastructure, not HOL
declarations. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString Flapjack.CakeParser.Grammar

/-- A `cmlPEG` parse-tree carrier. -/
abbrev CmlPT := ParseTree Token Nonterminal Locs

/-- A `cmlPEG` rule body. -/
abbrev CmlRule := PegSym Token Nonterminal (List CmlPT) (List HolChar)

/-- Prove one `cmlPEG` rule-table lookup by kernel reduction and register it in
    the `peg_step` simp set. -/
macro "cmlRuleLookup " name:ident " : " key:ident " => " rhs:term : command =>
  `(command|
    @[peg_step] theorem $name :
        cmlPEG.rules.lookup (mkNT .$key) = some $rhs := by
      rfl)

/-- The `nPbase` rule body. -/
noncomputable def nPbaseRule : CmlRule :=
  pegfCml
    (choicelCml [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList), tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
    (bindNT .nPbase)

theorem cmlPEG_rules_nPbase :
    cmlPEG.rules.lookup (mkNT .nPbase) = some nPbaseRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPbaseRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The first alternative of the `nPapp` rule body. -/
noncomputable def nPappFirstAlt : CmlRule :=
  seqlCml [pnt .nConstructorName, .rpt (pnt .nPbase) List.flatten]
    (fun pts => if pts.length = 1 then bindNT .nPapp (bindNT .nPbase pts)
      else match pts with
        | [] => []
        | [_] => []
        | _ => ptPapply pts)

/-- The `nPapp` rule body. -/
noncomputable def nPappRule : CmlRule :=
  choicelCml [nPappFirstAlt, pegfCml (pnt .nPbase) (bindNT .nPapp)]

theorem cmlPEG_rules_nPapp :
    cmlPEG.rules.lookup (mkNT .nPapp) = some nPappRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPappRule, nPappFirstAlt]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]
  rfl

/-- The `nPcons` rule body. -/
noncomputable def nPconsRule : CmlRule :=
  seqlCml [pnt .nPapp,
      tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)]
    (bindNT .nPcons)

theorem cmlPEG_rules_nPcons :
    cmlPEG.rules.lookup (mkNT .nPcons) = some nPconsRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPconsRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nTypeList2` rule body. -/
noncomputable def nTypeList2Rule : CmlRule :=
  seqlCml [pnt .nType, tokeq .commaT, pnt .nTypeList1] (bindNT .nTypeList2)

theorem cmlPEG_rules_nTypeList2 :
    cmlPEG.rules.lookup (mkNT .nTypeList2) = some nTypeList2Rule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nTypeList2Rule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nTypeList1` rule body. -/
noncomputable def nTypeList1Rule : CmlRule :=
  seqlCml [pnt .nType, tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
    (bindNT .nTypeList1)

theorem cmlPEG_rules_nTypeList1 :
    cmlPEG.rules.lookup (mkNT .nTypeList1) = some nTypeList1Rule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nTypeList1Rule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nType` rule body. -/
noncomputable def nTypeRule : CmlRule :=
  seqlCml [pnt .nPType, tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
    (bindNT .nType)

theorem cmlPEG_rules_nType :
    cmlPEG.rules.lookup (mkNT .nType) = some nTypeRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nTypeRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nPType` rule body. -/
noncomputable def nPTypeRule : CmlRule :=
  seqlCml [pnt .nDType, tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
    (bindNT .nPType)

theorem cmlPEG_rules_nPType :
    cmlPEG.rules.lookup (mkNT .nPType) = some nPTypeRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPTypeRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nDType` rule body. -/
noncomputable def nDTypeRule : CmlRule :=
  seqlCml [pnt .nTbase, .rpt (pnt .nTyOp) List.flatten]
    (fun subs => match subs with
      | [] => []
      | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
          (mkNd (mkNT .nDType) [h]) t])

theorem cmlPEG_rules_nDType :
    cmlPEG.rules.lookup (mkNT .nDType) = some nDTypeRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nDTypeRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]
  rfl

/-- The `nTbase` rule body. -/
noncomputable def nTbaseRule : CmlRule :=
  choicelCml [
    seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase),
    seqlCml [tokeq .lparT, pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
      (bindNT .nTbase),
    .tok isTyvarT (fun t => bindNT .nTbase (mktokLf t)),
    pegfCml (pnt .nTyOp) (bindNT .nTbase)]

theorem cmlPEG_rules_nTbase :
    cmlPEG.rules.lookup (mkNT .nTbase) = some nTbaseRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nTbaseRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nTyOp` rule body. -/
noncomputable def nTyOpRule : CmlRule :=
  pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT mktokLf]) (bindNT .nTyOp)

theorem cmlPEG_rules_nTyOp :
    cmlPEG.rules.lookup (mkNT .nTyOp) = some nTyOpRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nTyOpRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nUQConstructorName` rule entry of `cmlPEG`. -/
theorem cmlPEG_rules_nUQConstructorName :
    cmlPEG.rules.lookup (mkNT .nUQConstructorName) =
      some (pegUQConstructorName (ε := List HolChar)) := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nV` rule entry of `cmlPEG`. -/
theorem cmlPEG_rules_nV :
    cmlPEG.rules.lookup (mkNT .nV) =
      some (pegV (ε := List HolChar)) := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nUQTyOp` rule entry of `cmlPEG`. -/
theorem cmlPEG_rules_nUQTyOp :
    cmlPEG.rules.lookup (mkNT .nUQTyOp) =
      some (pegfCml (.tok isAlphaSym mktokLf) (bindNT .nUQTyOp)) := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nV` rule's ordered-choice alternatives. -/
noncomputable def nVRule : List CmlRule := [
  .tok (fun t => (destAlphaT t).bind (fun s =>
      if s ∉ ({ofString "before", ofString "div", ofString "mod", ofString "o"} : Set _) ∧
          s ≠ ofString "" ∧ !isUpperChar (strsub s 0) then some () else none) = some ())
    (fun t => bindNT .nV (mktokLf t)),
  pegfCml (tokSymP (fun s =>
    Flapjack.CakeParser.Grammar.validPrefixSym (MlString.explode s))) (bindNT .nV)]

theorem cmlPEG_rules_nV_choice :
    cmlPEG.rules.lookup (mkNT .nV) = some (choicelCml nVRule) := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nVRule, pegV]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nConstructorName` rule body. -/
noncomputable def nConstructorNameRule : CmlRule :=
  choicelCml [
    pegfCml (pnt .nUQConstructorName) (bindNT .nConstructorName),
    .tok (fun t => (destLongidT t).bind (fun p =>
        if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
          isUpperChar (strsub p.2 0) then some () else none) = some ())
      (fun t => bindNT .nConstructorName (mktokLf t))]

theorem cmlPEG_rules_nConstructorName :
    cmlPEG.rules.lookup (mkNT .nConstructorName) = some nConstructorNameRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nConstructorNameRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nPtuple` rule body. -/
noncomputable def nPtupleRule : CmlRule :=
  choicelCml [
    seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nPtuple),
    seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT] (bindNT .nPtuple)]

theorem cmlPEG_rules_nPtuple :
    cmlPEG.rules.lookup (mkNT .nPtuple) = some nPtupleRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPtupleRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nPattern` rule body. -/
noncomputable def nPatternRule : CmlRule :=
  seqlCml [pnt .nPas, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
    (bindNT .nPattern)

theorem cmlPEG_rules_nPattern :
    cmlPEG.rules.lookup (mkNT .nPattern) = some nPatternRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPatternRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nPatternList` rule body. -/
noncomputable def nPatternListRule : CmlRule :=
  seqlCml [pnt .nPattern,
      tryCml (seqlCml [tokeq .commaT, pnt .nPatternList] id)]
    (bindNT .nPatternList)

theorem cmlPEG_rules_nPatternList :
    cmlPEG.rules.lookup (mkNT .nPatternList) = some nPatternListRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPatternListRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nPas` rule body. -/
noncomputable def nPasRule : CmlRule :=
  seqlCml [tryCml (seqlCml [pnt .nV, tokeq .asT] id), pnt .nPcons]
    (bindNT .nPas)

theorem cmlPEG_rules_nPas :
    cmlPEG.rules.lookup (mkNT .nPas) = some nPasRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPasRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-- The `nOpID` rule's ordered-choice alternatives. -/
def nOpIDRule : List CmlRule := [
  .tok (fun t => (destLongidT t).bind (fun p =>
      if p.2 ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nOpID (mktokLf t)),
  .tok (fun t => (destSymbolT t).bind (fun s =>
      if s ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nOpID (mktokLf t)),
  .tok (fun t => (destAlphaT t).bind (fun s =>
      if s ≠ ofString "" then some () else none) = some ())
    (fun t => bindNT .nOpID (mktokLf t)),
  pegfCml (tokeq .starT) (bindNT .nOpID),
  pegfCml (tokeq .equalsT) (bindNT .nOpID)]

theorem cmlPEG_rules_nOpID_choice :
    cmlPEG.rules.lookup (mkNT .nOpID) = some (choicelCml nOpIDRule) := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nOpIDRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

/-! The remaining nonterminal lookups use the shared `cmlRuleLookup` command
macro, which closes each lookup by kernel reduction. -/

attribute [peg_step] cmlPEG_rules_nPbase cmlPEG_rules_nPapp cmlPEG_rules_nPcons
  cmlPEG_rules_nTypeList2 cmlPEG_rules_nTypeList1 cmlPEG_rules_nType
  cmlPEG_rules_nPType cmlPEG_rules_nDType cmlPEG_rules_nTbase
  cmlPEG_rules_nTyOp cmlPEG_rules_nUQConstructorName cmlPEG_rules_nUQTyOp
  cmlPEG_rules_nV_choice cmlPEG_rules_nConstructorName cmlPEG_rules_nPtuple
  cmlPEG_rules_nPattern cmlPEG_rules_nPatternList cmlPEG_rules_nPas

cmlRuleLookup cmlPEG_rules_nTyvarN : nTyvarN =>
  pegfCml (.tok isTyvarT mktokLf) (bindNT .nTyvarN)

cmlRuleLookup cmlPEG_rules_nFQV : nFQV =>
  choicelCml [pegfCml (pnt .nV) (bindNT .nFQV), pegLongV]

cmlRuleLookup cmlPEG_rules_nEapp : nEapp =>
  seqlCml [pnt .nEbase, .rpt (pnt .nEbase) List.flatten]
    (fun l => match l with
      | [] => []
      | h :: t => [List.foldl (fun a b => mkNd (mkNT .nEapp) [a, b])
          (mkNd (mkNT .nEapp) [h]) t])

cmlRuleLookup cmlPEG_rules_nElist1 : nElist1 =>
  seqlCml [pnt .nE, tryCml (seqlCml [tokeq .commaT, pnt .nElist1] id)]
    (bindNT .nElist1)

cmlRuleLookup cmlPEG_rules_nMultOps : nMultOps =>
  pegfCml (choicelCml
      (tokSymP (fun s => validMultSym (MlString.explode s)) ::
        List.map tokeq [.starT, .alphaT (ofString "mod"), .alphaT (ofString "div")]))
    (bindNT .nMultOps)

cmlRuleLookup cmlPEG_rules_nAddOps : nAddOps =>
  pegfCml (tokSymP (fun s => validAddSym (MlString.explode s))) (bindNT .nAddOps)

cmlRuleLookup cmlPEG_rules_nRelOps : nRelOps =>
  pegfCml (choicelCml [tokeq .equalsT,
      tokSymP (fun s => validRelSym (MlString.explode s))]) (bindNT .nRelOps)

cmlRuleLookup cmlPEG_rules_nListOps : nListOps =>
  pegfCml (tokSymP (fun s => validListSym (MlString.explode s))) (bindNT .nListOps)

cmlRuleLookup cmlPEG_rules_nCompOps : nCompOps =>
  pegfCml (choicelCml [tokeq (.symbolT (ofString ":=")),
      tokeq (.alphaT (ofString "o"))]) (bindNT .nCompOps)

cmlRuleLookup cmlPEG_rules_nOpID : nOpID =>
  choicelCml nOpIDRule

cmlRuleLookup cmlPEG_rules_nEliteral : nEliteral =>
  choicelCml [
    .tok isInt (fun t => bindNT .nEliteral (mktokLf t)),
    .tok isString (fun t => bindNT .nEliteral (mktokLf t)),
    .tok isCharT (fun t => bindNT .nEliteral (mktokLf t)),
    .tok isWordT (fun t => bindNT .nEliteral (mktokLf t)),
    .tok (fun t => (destFFIT t).isSome) (fun t => bindNT .nEliteral (mktokLf t))]

cmlRuleLookup cmlPEG_rules_nEbase : nEbase =>
  choicelCml [
    pegfCml (pnt .nEliteral) (bindNT .nEbase),
    seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nEbase),
    pegEbaseParen,
    seqlCml [tokeq .lbrackT, tryCml (pnt .nElist1), tokeq .rbrackT]
      (bindNT .nEbase),
    seqlCml [tokeq .letT, pnt .nLetDecs, tokeq .inT, pnt .nEseq, tokeq .endT]
      (bindNT .nEbase),
    pegfCml (pnt .nFQV) (bindNT .nEbase),
    pegfCml (pnt .nConstructorName) (bindNT .nEbase),
    seqlCml [tokeq .opT, pnt .nOpID] (bindNT .nEbase)]

cmlRuleLookup cmlPEG_rules_nEseq : nEseq =>
  seqlCml [pnt .nE, tryCml (seqlCml [tokeq .semicolonT, pnt .nEseq] id)]
    (bindNT .nEseq)

cmlRuleLookup cmlPEG_rules_nEmult : nEmult =>
  pegLinfix (mkNT .nEmult) (pnt .nEapp) (pnt .nMultOps)

cmlRuleLookup cmlPEG_rules_nEadd : nEadd =>
  pegLinfix (mkNT .nEadd) (pnt .nEmult) (pnt .nAddOps)

cmlRuleLookup cmlPEG_rules_nElistop : nElistop =>
  seqlCml [pnt .nEadd, tryCml (seqlCml [pnt .nListOps, pnt .nElistop] id)]
    (bindNT .nElistop)

cmlRuleLookup cmlPEG_rules_nErel : nErel =>
  pegLinfix (mkNT .nErel) (pnt .nElistop) (pnt .nRelOps)

cmlRuleLookup cmlPEG_rules_nEcomp : nEcomp =>
  pegLinfix (mkNT .nEcomp) (pnt .nErel) (pnt .nCompOps)

cmlRuleLookup cmlPEG_rules_nEbefore : nEbefore =>
  pegLinfix (mkNT .nEbefore) (pnt .nEcomp) (tokeq (.alphaT (ofString "before")))

cmlRuleLookup cmlPEG_rules_nEtyped : nEtyped =>
  seqlCml [pnt .nEbefore, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
    (bindNT .nEtyped)

cmlRuleLookup cmlPEG_rules_nElogicAND : nElogicAND =>
  pegLinfix (mkNT .nElogicAND) (pnt .nEtyped) (tokeq .andalsoT)

cmlRuleLookup cmlPEG_rules_nElogicOR : nElogicOR =>
  pegLinfix (mkNT .nElogicOR) (pnt .nElogicAND) (tokeq .orelseT)

cmlRuleLookup cmlPEG_rules_nEhandle : nEhandle =>
  seqlCml [pnt .nElogicOR, tryCml (seqlCml [tokeq .handleT, pnt .nPEs] id)]
    (bindNT .nEhandle)

cmlRuleLookup cmlPEG_rules_nE : nE =>
  choicelCml [
    seqlCml [tokeq .raiseT, pnt .nE] (bindNT .nE),
    pegfCml (pnt .nEhandle) (bindNT .nE),
    seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nE]
      (bindNT .nE),
    seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE] (bindNT .nE),
    seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs] (bindNT .nE)]

cmlRuleLookup cmlPEG_rules_nPEs : nPEs =>
  seqlCml [pnt .nPattern, tokeq .darrowT, pnt .nPE] (bindNT .nPEs)

cmlRuleLookup cmlPEG_rules_nPE : nPE =>
  choicelCml [
    seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
      (bindNT .nPE),
    seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs] (bindNT .nPE),
    seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE] (bindNT .nPE),
    seqlCml [tokeq .raiseT, pnt .nPE] (bindNT .nPE),
    seqlCml [pnt .nElogicOR, pnt .nPEsfx] (bindNT .nPE)]

cmlRuleLookup cmlPEG_rules_nPEsfx : nPEsfx =>
  choicelCml [
    seqlCml [tokeq .handleT, pnt .nPEs] (bindNT .nPEsfx),
    seqlCml [tokeq .barT, pnt .nPEs] (bindNT .nPEsfx),
    pegfCml (.empty []) (bindNT .nPEsfx)]

cmlRuleLookup cmlPEG_rules_nAndFDecls : nAndFDecls =>
  pegLinfix (mkNT .nAndFDecls) (pnt .nFDecl) (tokeq .andT)

cmlRuleLookup cmlPEG_rules_nFDecl : nFDecl =>
  seqlCml [pnt .nV, pnt .nPbaseList1, tokeq .equalsT, pnt .nE]
    (bindNT .nFDecl)

cmlRuleLookup cmlPEG_rules_nPbaseList1 : nPbaseList1 =>
  seqlCml [pnt .nPbase, tryCml (pnt .nPbaseList1)] (bindNT .nPbaseList1)

cmlRuleLookup cmlPEG_rules_nPTbase : nPTbase =>
  choicelCml [
    seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nPTbase),
    .tok isTyvarT (fun t => bindNT .nPTbase (mktokLf t)),
    pegfCml (pnt .nTyOp) (bindNT .nPTbase)]

cmlRuleLookup cmlPEG_rules_nTbaseList : nTbaseList =>
  pegfCml (tryCml (seqlCml [pnt .nPTbase, pnt .nTbaseList] id))
    (bindNT .nTbaseList)

cmlRuleLookup cmlPEG_rules_nTypeName : nTypeName =>
  choicelCml [
    pegfCml (pnt .nUQTyOp) (bindNT .nTypeName),
    seqlCml [tokeq .lparT, pnt .nTyVarList, tokeq .rparT, pnt .nUQTyOp]
      (bindNT .nTypeName),
    seqlCml [.tok isTyvarT mktokLf, pnt .nUQTyOp] (bindNT .nTypeName)]

cmlRuleLookup cmlPEG_rules_nTyVarList : nTyVarList =>
  pegLinfix (mkNT .nTyVarList) (pnt .nTyvarN) (tokeq .commaT)

cmlRuleLookup cmlPEG_rules_nTypeDec : nTypeDec =>
  pegTypeDec

cmlRuleLookup cmlPEG_rules_nDtypeDecl : nDtypeDecl =>
  seqlCml [pnt .nTypeName, tokeq .equalsT,
      pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT)]
    (bindNT .nDtypeDecl)

cmlRuleLookup cmlPEG_rules_nDconstructor : nDconstructor =>
  seqlCml [pnt .nUQConstructorName, pnt .nTbaseList] (bindNT .nDconstructor)

cmlRuleLookup cmlPEG_rules_nLetDec : nLetDec =>
  choicelCml [
    seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE]
      (bindNT .nLetDec),
    seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nLetDec)]

cmlRuleLookup cmlPEG_rules_nLetDecs : nLetDecs =>
  choicelCml [
    seqlCml [pnt .nLetDec, pnt .nLetDecs] (bindNT .nLetDecs),
    seqlCml [tokeq .semicolonT, pnt .nLetDecs] (bindNT .nLetDecs),
    pegfCml (.empty []) (bindNT .nLetDecs)]

cmlRuleLookup cmlPEG_rules_nDecl : nDecl =>
  choicelCml [
    seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE] (bindNT .nDecl),
    seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nDecl),
    seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nDecl),
    seqlCml [tokeq .localT, pnt .nDecls, tokeq .inT, pnt .nDecls, tokeq .endT]
      (bindNT .nDecl),
    seqlCml [pnt .nTypeDec] (bindNT .nDecl),
    seqlCml [pnt .nTypeAbbrevDec] (bindNT .nDecl),
    seqlCml [pnt .nStructure] (bindNT .nDecl)]

cmlRuleLookup cmlPEG_rules_nTypeAbbrevDec : nTypeAbbrevDec =>
  seqlCml [tokeq .typeT, pnt .nTypeName, tokeq .equalsT, pnt .nType]
    (bindNT .nTypeAbbrevDec)

cmlRuleLookup cmlPEG_rules_nDecls : nDecls =>
  choicelCml [
    seqlCml [pnt .nDecl, pnt .nDecls] (bindNT .nDecls),
    seqlCml [tokeq .semicolonT, pnt .nDecls] (bindNT .nDecls),
    pegfCml (.empty []) (bindNT .nDecls)]

cmlRuleLookup cmlPEG_rules_nOptTypEqn : nOptTypEqn =>
  choicelCml [
    seqlCml [tokeq .equalsT, pnt .nType] (bindNT .nOptTypEqn),
    pegfCml (.empty []) (bindNT .nOptTypEqn)]

cmlRuleLookup cmlPEG_rules_nSpecLine : nSpecLine =>
  choicelCml [
    seqlCml [tokeq .valT, pnt .nV, tokeq .colonT, pnt .nType] (bindNT .nSpecLine),
    seqlCml [tokeq .typeT, pnt .nTypeName, pnt .nOptTypEqn] (bindNT .nSpecLine),
    seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nSpecLine),
    pegfCml (pnt .nTypeDec) (bindNT .nSpecLine)]

cmlRuleLookup cmlPEG_rules_nSpecLineList : nSpecLineList =>
  choicelCml [
    seqlCml [pnt .nSpecLine, pnt .nSpecLineList] (bindNT .nSpecLineList),
    seqlCml [tokeq .semicolonT, pnt .nSpecLineList] (bindNT .nSpecLineList),
    pegfCml (.empty []) (bindNT .nSpecLineList)]

cmlRuleLookup cmlPEG_rules_nSignatureValue : nSignatureValue =>
  seqlCml [tokeq .sigT, pnt .nSpecLineList, tokeq .endT]
    (bindNT .nSignatureValue)

cmlRuleLookup cmlPEG_rules_nOptionalSignatureAscription : nOptionalSignatureAscription =>
  pegfCml (tryCml (seqlCml [tokeq .sealT, pnt .nSignatureValue] id))
    (bindNT .nOptionalSignatureAscription)

cmlRuleLookup cmlPEG_rules_nStructName : nStructName =>
  pegStructName

cmlRuleLookup cmlPEG_rules_nStructure : nStructure =>
  seqlCml [tokeq .structureT, pnt .nStructName, pnt .nOptionalSignatureAscription,
      tokeq .equalsT, tokeq .structT, pnt .nDecls, tokeq .endT]
    (bindNT .nStructure)

cmlRuleLookup cmlPEG_rules_nTopLevelDecs : nTopLevelDecs =>
  choicelCml [
    seqlCml [pnt .nE, tokeq .semicolonT, pnt .nTopLevelDecs]
      (bindNT .nTopLevelDecs),
    seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs),
    seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs),
    pegfCml (.empty []) (bindNT .nTopLevelDecs)]

cmlRuleLookup cmlPEG_rules_nNonETopLevelDecs : nNonETopLevelDecs =>
  choicelCml [
    seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nNonETopLevelDecs),
    seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nNonETopLevelDecs),
    pegfCml (.empty []) (bindNT .nNonETopLevelDecs)]

/-! Definitional unfoldings of the named rule bodies in the `peg_step` set. -/

@[peg_step] theorem nPbaseRule_unfold : nPbaseRule =
    pegfCml
      (choicelCml [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList), tokeq .rbrackT] id,
          seqlCml [tokeq .opT, pnt .nOpID] id])
      (bindNT .nPbase) := rfl

@[peg_step] theorem nPappFirstAlt_unfold : nPappFirstAlt =
    seqlCml [pnt .nConstructorName, .rpt (pnt .nPbase) List.flatten]
      (fun pts => if pts.length = 1 then bindNT .nPapp (bindNT .nPbase pts)
        else match pts with
          | [] => []
          | [_] => []
          | _ => ptPapply pts) := rfl

@[peg_step] theorem nPappRule_unfold : nPappRule =
    choicelCml [nPappFirstAlt, pegfCml (pnt .nPbase) (bindNT .nPapp)] := rfl

@[peg_step] theorem nPconsRule_unfold : nPconsRule =
    seqlCml [pnt .nPapp,
        tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)]
      (bindNT .nPcons) := rfl

@[peg_step] theorem nTypeList2Rule_unfold : nTypeList2Rule =
    seqlCml [pnt .nType, tokeq .commaT, pnt .nTypeList1] (bindNT .nTypeList2) := rfl

@[peg_step] theorem nTypeList1Rule_unfold : nTypeList1Rule =
    seqlCml [pnt .nType, tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
      (bindNT .nTypeList1) := rfl

@[peg_step] theorem nTypeRule_unfold : nTypeRule =
    seqlCml [pnt .nPType, tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
      (bindNT .nType) := rfl

@[peg_step] theorem nPTypeRule_unfold : nPTypeRule =
    seqlCml [pnt .nDType, tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
      (bindNT .nPType) := rfl

@[peg_step] theorem nDTypeRule_unfold : nDTypeRule =
    seqlCml [pnt .nTbase, .rpt (pnt .nTyOp) List.flatten]
      (fun subs => match subs with
        | [] => []
        | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
            (mkNd (mkNT .nDType) [h]) t]) := rfl

@[peg_step] theorem nTbaseRule_unfold : nTbaseRule =
    choicelCml [
      seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase),
      seqlCml [tokeq .lparT, pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
        (bindNT .nTbase),
      .tok isTyvarT (fun t => bindNT .nTbase (mktokLf t)),
      pegfCml (pnt .nTyOp) (bindNT .nTbase)] := rfl

@[peg_step] theorem nTyOpRule_unfold : nTyOpRule =
    pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT mktokLf])
      (bindNT .nTyOp) := rfl

@[peg_step] theorem nVRule_unfold : nVRule = [
    .tok (fun t => (destAlphaT t).bind (fun s =>
        if s ∉ ({ofString "before", ofString "div", ofString "mod", ofString "o"} : Set _) ∧
            s ≠ ofString "" ∧ !isUpperChar (strsub s 0) then some () else none) = some ())
      (fun t => bindNT .nV (mktokLf t)),
    pegfCml (tokSymP (fun s =>
      Flapjack.CakeParser.Grammar.validPrefixSym (MlString.explode s))) (bindNT .nV)] := rfl

@[peg_step] theorem nConstructorNameRule_unfold : nConstructorNameRule =
    choicelCml [
      pegfCml (pnt .nUQConstructorName) (bindNT .nConstructorName),
      .tok (fun t => (destLongidT t).bind (fun p =>
          if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
            isUpperChar (strsub p.2 0) then some () else none) = some ())
        (fun t => bindNT .nConstructorName (mktokLf t))] := rfl

@[peg_step] theorem nPtupleRule_unfold : nPtupleRule =
    choicelCml [
      seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nPtuple),
      seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT] (bindNT .nPtuple)] := rfl

@[peg_step] theorem nPatternRule_unfold : nPatternRule =
    seqlCml [pnt .nPas, tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
      (bindNT .nPattern) := rfl

@[peg_step] theorem nPatternListRule_unfold : nPatternListRule =
    seqlCml [pnt .nPattern,
        tryCml (seqlCml [tokeq .commaT, pnt .nPatternList] id)]
      (bindNT .nPatternList) := rfl

@[peg_step] theorem nPasRule_unfold : nPasRule =
    seqlCml [tryCml (seqlCml [pnt .nV, tokeq .asT] id), pnt .nPcons]
      (bindNT .nPas) := rfl

@[peg_step] theorem nOpIDRule_unfold : nOpIDRule = [
    .tok (fun t => (destLongidT t).bind (fun p =>
        if p.2 ≠ ofString "" then some () else none) = some ())
      (fun t => bindNT .nOpID (mktokLf t)),
    .tok (fun t => (destSymbolT t).bind (fun s =>
        if s ≠ ofString "" then some () else none) = some ())
      (fun t => bindNT .nOpID (mktokLf t)),
    .tok (fun t => (destAlphaT t).bind (fun s =>
        if s ≠ ofString "" then some () else none) = some ())
      (fun t => bindNT .nOpID (mktokLf t)),
    pegfCml (tokeq .starT) (bindNT .nOpID),
    pegfCml (tokeq .equalsT) (bindNT .nOpID)] := rfl

/-! Definitional unfoldings for the named sub-grammar bodies. -/

@[peg_step] theorem pegLongV_unfold {ε : Type} :
    (pegLongV (ε := ε)) =
      .tok (fun t => (destLongidT t).bind (fun p =>
          if p.2 ≠ ofString "" ∧
              (!isAlphaChar (strsub p.2 0) || !isUpperChar (strsub p.2 0))
          then some () else none) = some ())
        (fun t => bindNT .nFQV (mktokLf t)) := rfl

@[peg_step] theorem pegUQConstructorName_unfold {ε : Type} :
    (pegUQConstructorName (ε := ε)) =
      .tok (fun t => (destAlphaT t).bind (fun s =>
          if s ≠ ofString "" ∧ isUpperChar (strsub s 0) then some () else none) = some ())
        (fun t => bindNT .nUQConstructorName (mktokLf t)) := rfl

@[peg_step] theorem pegTypeDec_unfold {ε : Type} :
    (pegTypeDec (ε := ε)) =
      .seq (tokeq .datatypeT)
        (pegLinfix (mkNT .nDtypeDecls) (pnt .nDtypeDecl) (tokeq .andT))
        (fun l1 l2 => bindNT .nTypeDec (l1 ++ l2)) := rfl

@[peg_step] theorem pegEbaseParen_unfold {ε : Type} :
    (pegEbaseParen (ε := ε)) =
      seqlCml [tokeq .lparT, pnt .nE,
          choicelCml [tokeq .rparT,
            seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
            seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
        pegEbaseParenFn := rfl

@[peg_step] theorem pegStructName_unfold {ε : Type} :
    (pegStructName (ε := ε)) =
      .tok (fun t => (destAlphaT t).bind (fun s =>
          if s ≠ ofString "" then some () else none) = some ())
        (fun t => bindNT .nStructName (mktokLf t)) := rfl

@[peg_step] theorem pegLinfix_unfold {α β ε : Type} (tgtnt : Sum β Nat)
    (rptsym opsym : PegSym α β (List (ParseTree α β Locs)) ε) :
    pegLinfix tgtnt rptsym opsym =
      .seq rptsym (.rpt (.seq opsym rptsym (· ++ ·)) List.flatten)
        (fun a b => match a with
          | [] => []
          | h :: _ => [mkLinfix tgtnt (mkNd tgtnt [h]) b]) := rfl

end Flapjack.CakeParser
