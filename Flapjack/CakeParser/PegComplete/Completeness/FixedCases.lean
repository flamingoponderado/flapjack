module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes
public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes

@[expose] public section

/-! Completeness cases for fixed and `X (sep Y)?` rules of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nPEs (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPEs) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPEs) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPEs)
    (hfringe : realFringe (mkNd (mkNT .nPEs) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPEs) id)
      (.success sfx [mkNd (mkNT .nPEs) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PEs
  have hprod : subs.map treeHead =
      [.nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nPE)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPEs) =
      seqlCml [pnt .nPattern, tokeq .darrowT, pnt .nPE] (bindNT .nPEs) :=
    holFapply_of_lookup cmlPEG_rules_nPEs
  exact complete_fixedSep_case (Head := .nPattern) (Inner := .nPE)
    (N := .nPEs) (sep := .darrowT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomInner := by complete_dom)
    (hsubInner := by operator_side)
    (hsepHead := by operator_side)
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nSignatureValue (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nSignatureValue) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nSignatureValue) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nSignatureValue)
    (hfringe : realFringe (mkNd (mkNT .nSignatureValue) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nSignatureValue) id)
      (.success sfx [mkNd (mkNT .nSignatureValue) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_SignatureValue
  have hprod : subs.map treeHead =
      [.tok .sigT, .nt (mkNT .nSpecLineList), .tok .endT] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nSignatureValue) =
      seqlCml [tokeq .sigT, pnt .nSpecLineList, tokeq .endT]
        (bindNT .nSignatureValue) :=
    holFapply_of_lookup cmlPEG_rules_nSignatureValue
  exact complete_tok_nt_tok_case (N := .nSignatureValue)
    (N1 := .nSpecLineList) (tok1 := .sigT) (tok2 := .endT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdom1 := by complete_dom)
    (hstopTok2 := by operator_side)
    subs ih hvalid pfx sfx hfringe hprod

theorem complete_nTypeAbbrevDec (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTypeAbbrevDec) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTypeAbbrevDec) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeAbbrevDec)
    (hfringe : realFringe (mkNd (mkNT .nTypeAbbrevDec) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTypeAbbrevDec) id)
      (.success sfx [mkNd (mkNT .nTypeAbbrevDec) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TypeAbbrevDec
  have hprod : subs.map treeHead =
      [.tok .typeT, .nt (mkNT .nTypeName), .tok .equalsT,
        .nt (mkNT .nType)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nTypeAbbrevDec) =
      seqlCml [tokeq .typeT, pnt .nTypeName, tokeq .equalsT, pnt .nType]
        (bindNT .nTypeAbbrevDec) :=
    holFapply_of_lookup cmlPEG_rules_nTypeAbbrevDec
  exact complete_tok_nt_tok_nt_case (N := .nTypeAbbrevDec)
    (N1 := .nTypeName) (N2 := .nType) (tok1 := .typeT) (tok2 := .equalsT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdom1 := by complete_dom) (hdom2 := by complete_dom)
    (hstopTok2 := by operator_side)
    (hsubN2 := by operator_side)
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nEtyped (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEtyped) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEtyped) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEtyped)
    (hfringe : realFringe (mkNd (mkNT .nEtyped) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEtyped) id)
      (.success sfx [mkNd (mkNT .nEtyped) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Etyped
  have hprod : subs.map treeHead = [.nt (mkNT .nEbefore)] ∨
      subs.map treeHead =
        [.nt (mkNT .nEbefore), .tok .colonT, .nt (mkNT .nType)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nEtyped) =
      seqlCml [pnt .nEbefore,
        tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
        (bindNT .nEtyped) :=
    holFapply_of_lookup cmlPEG_rules_nEtyped
  exact complete_trySep_case (Head := .nEbefore) (Tail := .nType)
    (N := .nEtyped) (sep := .colonT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := by operator_side)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nEhandle (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEhandle) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEhandle) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEhandle)
    (hfringe : realFringe (mkNd (mkNT .nEhandle) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEhandle) id)
      (.success sfx [mkNd (mkNT .nEhandle) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Ehandle
  have hprod : subs.map treeHead = [.nt (mkNT .nElogicOR)] ∨
      subs.map treeHead =
        [.nt (mkNT .nElogicOR), .tok .handleT, .nt (mkNT .nPEs)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nEhandle) =
      seqlCml [pnt .nElogicOR,
        tryCml (seqlCml [tokeq .handleT, pnt .nPEs] id)]
        (bindNT .nEhandle) :=
    holFapply_of_lookup cmlPEG_rules_nEhandle
  exact complete_trySep_case (Head := .nElogicOR) (Tail := .nPEs)
    (N := .nEhandle) (sep := .handleT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := by operator_side)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nPattern (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPattern) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPattern) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPattern)
    (hfringe : realFringe (mkNd (mkNT .nPattern) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPattern) id)
      (.success sfx [mkNd (mkNT .nPattern) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Pattern
  have hprod : subs.map treeHead = [.nt (mkNT .nPas)] ∨
      subs.map treeHead =
        [.nt (mkNT .nPas), .tok .colonT, .nt (mkNT .nType)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPattern) =
      seqlCml [pnt .nPas,
        tryCml (seqlCml [tokeq .colonT, pnt .nType] id)]
        (bindNT .nPattern) :=
    holFapply_of_lookup cmlPEG_rules_nPattern
  exact complete_trySep_case (Head := .nPas) (Tail := .nType)
    (N := .nPattern) (sep := .colonT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := by operator_side)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nPatternList (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPatternList) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPatternList) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPatternList)
    (hfringe : realFringe (mkNd (mkNT .nPatternList) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPatternList) id)
      (.success sfx [mkNd (mkNT .nPatternList) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PatternList
  have hprod : subs.map treeHead = [.nt (mkNT .nPattern)] ∨
      subs.map treeHead =
        [.nt (mkNT .nPattern), .tok .commaT, .nt (mkNT .nPatternList)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPatternList) =
      seqlCml [pnt .nPattern,
        tryCml (seqlCml [tokeq .commaT, pnt .nPatternList] id)]
        (bindNT .nPatternList) :=
    holFapply_of_lookup cmlPEG_rules_nPatternList
  exact complete_trySep_case (Head := .nPattern) (Tail := .nPatternList)
    (N := .nPatternList) (sep := .commaT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := subset_rfl)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nPcons (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPcons) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPcons) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons)
    (hfringe : realFringe (mkNd (mkNT .nPcons) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPcons) id)
      (.success sfx [mkNd (mkNT .nPcons) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Pcons
  have hprod : subs.map treeHead = [.nt (mkNT .nPapp)] ∨
      subs.map treeHead =
        [.nt (mkNT .nPapp), .tok (.symbolT (ofString "::")),
          .nt (mkNT .nPcons)] := by
    simpa [or_comm] using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPcons) =
      seqlCml [pnt .nPapp,
        tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)]
        (bindNT .nPcons) :=
    holFapply_of_lookup cmlPEG_rules_nPcons
  exact complete_trySep_case (Head := .nPapp) (Tail := .nPcons)
    (N := .nPcons) (sep := .symbolT (ofString "::"))
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := subset_rfl)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nEseq (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEseq) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEseq) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEseq)
    (hfringe : realFringe (mkNd (mkNT .nEseq) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEseq) id)
      (.success sfx [mkNd (mkNT .nEseq) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Eseq
  have hprod : subs.map treeHead = [.nt (mkNT .nE)] ∨
      subs.map treeHead =
        [.nt (mkNT .nE), .tok .semicolonT, .nt (mkNT .nEseq)] := by
    simpa [or_comm] using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nEseq) =
      seqlCml [pnt .nE,
        tryCml (seqlCml [tokeq .semicolonT, pnt .nEseq] id)]
        (bindNT .nEseq) :=
    holFapply_of_lookup cmlPEG_rules_nEseq
  exact complete_trySep_case (Head := .nE) (Tail := .nEseq)
    (N := .nEseq) (sep := .semicolonT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := subset_rfl)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nElist1 (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nElist1) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nElist1) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nElist1)
    (hfringe : realFringe (mkNd (mkNT .nElist1) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nElist1) id)
      (.success sfx [mkNd (mkNT .nElist1) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Elist1
  have hprod : subs.map treeHead = [.nt (mkNT .nE)] ∨
      subs.map treeHead =
        [.nt (mkNT .nE), .tok .commaT, .nt (mkNT .nElist1)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nElist1) =
      seqlCml [pnt .nE,
        tryCml (seqlCml [tokeq .commaT, pnt .nElist1] id)]
        (bindNT .nElist1) :=
    holFapply_of_lookup cmlPEG_rules_nElist1
  exact complete_trySep_case (Head := .nE) (Tail := .nElist1)
    (N := .nElist1) (sep := .commaT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := by operator_side) (hsubTail := subset_rfl)
    (hsepHead := by operator_side) (hsepNot := by operator_side)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

end Flapjack.CakeParser
