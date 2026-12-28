module

public import Flapjack.CakeParser.PegCmlGrammar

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

end Flapjack.CakeParser
