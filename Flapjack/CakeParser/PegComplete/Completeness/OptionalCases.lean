module

public import Flapjack.CakeParser.PegComplete.Completeness.OptionalShapes

@[expose] public section

/-! Completeness cases for optional-tail rules of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nElistop (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nElistop) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nElistop) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nElistop)
    (hfringe : realFringe (mkNd (mkNT .nElistop) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nElistop) id)
      (.success sfx [mkNd (mkNT .nElistop) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Elistop
  have hprod : subs.map treeHead = [.nt (mkNT .nEadd)] ∨
      subs.map treeHead =
        [.nt (mkNT .nEadd), .nt (mkNT .nListOps),
          .nt (mkNT .nElistop)] := by
    simpa [or_comm] using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nElistop) =
      seqlCml [pnt .nEadd,
        tryCml (seqlCml [pnt .nListOps, pnt .nElistop] id)]
        (bindNT .nElistop) :=
    holFapply_of_lookup cmlPEG_rules_nElistop
  have hsepHead : ∀ t, t ∈ firstSet cmlG [.nt (mkNT .nListOps)] →
      t ∈ stoppers .nEadd := by
    intro t ht
    have hb := firstSet_nListOps_notin_nEbase ht
    have hm := fun h => firstSet_nListOps_notin_nMultOps ht h
    have ha := fun h => firstSet_nListOps_notin_nAddOps ht h
    simp [stoppers]
    tauto
  exact complete_tryPntSep_case (Head := .nEadd) (SepN := .nListOps)
    (Tail := .nElistop) (N := .nElistop)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomSep := by complete_dom)
    (hdomTail := by complete_dom) (hSepMemG := by ntsMem)
    (hsubHead := by operator_side) (hsubTail := subset_rfl)
    (hsepHead := hsepHead)
    (hsepNot := by
      intro t ht hmem
      simp [stoppers] at ht
      tauto)
    (hSepStop := by simp [stoppers])
    (hnotNullHead := not_nullable_Eadd)
    (hnotNullSep := not_nullable_ListOps)
    (hnotPeg0Sep := notPeg0_nListOps)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nOptionalSignatureAscription (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nOptionalSignatureAscription) subs))
    (hvalid : validLptree cmlG
      (mkNd (mkNT .nOptionalSignatureAscription) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nOptionalSignatureAscription)
    (hfringe : realFringe (mkNd (mkNT .nOptionalSignatureAscription) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx,
      .nt (mkNT .nOptionalSignatureAscription) id)
      (.success sfx [mkNd (mkNT .nOptionalSignatureAscription) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe
      cmlG_fapply_OptionalSignatureAscription
  have hprod : subs.map treeHead = [] ∨
      subs.map treeHead =
        [.tok .sealT, .nt (mkNT .nSignatureValue)] := by
    simpa [or_comm] using hprodF
  have hruleF :
      holFapply cmlPEG.rules (mkNT .nOptionalSignatureAscription) =
        pegfCml (tryCml (seqlCml [tokeq .sealT,
          pnt .nSignatureValue] id))
          (bindNT .nOptionalSignatureAscription) :=
    holFapply_of_lookup cmlPEG_rules_nOptionalSignatureAscription
  exact complete_pegf_try_tok_nt_case (tok := .sealT)
    (Tail := .nSignatureValue) (N := .nOptionalSignatureAscription)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomTail := by complete_dom)
    (hsubTail := by operator_side)
    (hsepNot := by operator_side)
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nOptTypEqn (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nOptTypEqn) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nOptTypEqn) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nOptTypEqn)
    (hfringe : realFringe (mkNd (mkNT .nOptTypEqn) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nOptTypEqn) id)
      (.success sfx [mkNd (mkNT .nOptTypEqn) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_OptTypEqn
  have hprod : subs.map treeHead = [] ∨
      subs.map treeHead =
        [.tok .equalsT, .nt (mkNT .nType)] := by
    simpa [or_comm] using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nOptTypEqn) =
      choicelCml [seqlCml [tokeq .equalsT, pnt .nType]
          (bindNT .nOptTypEqn),
        pegfCml (.empty []) (bindNT .nOptTypEqn)] :=
    holFapply_of_lookup cmlPEG_rules_nOptTypEqn
  exact complete_optTokTail_case (tok := .equalsT) (Tail := .nType)
    (N := .nOptTypEqn)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomTail := by complete_dom)
    (hsubTail := by operator_side)
    (hsepNot := by operator_side)
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nPbaseList1 (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPbaseList1) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPbaseList1) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPbaseList1)
    (hfringe : realFringe (mkNd (mkNT .nPbaseList1) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPbaseList1) id)
      (.success sfx [mkNd (mkNT .nPbaseList1) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PbaseList1
  have hprod : subs.map treeHead = [.nt (mkNT .nPbase)] ∨
      subs.map treeHead =
        [.nt (mkNT .nPbase), .nt (mkNT .nPbaseList1)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPbaseList1) =
      seqlCml [pnt .nPbase, tryCml (pnt .nPbaseList1)]
        (bindNT .nPbaseList1) :=
    holFapply_of_lookup cmlPEG_rules_nPbaseList1
  refine complete_optTail_case (Head := .nPbase) (Tail := .nPbaseList1)
    (N := .nPbaseList1)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hTailMemG := by ntsMem)
    (hsubTail := subset_rfl)
    (hHeadStop := by simp [stoppers])
    (hTailNotIn := by
      intro t ht hmem
      rw [firstSet_nPbaseList1 []] at hmem
      simp [stoppers] at ht
      exact ht hmem)
    (hnotPeg0Tail := notPeg0_nPbaseList1)
    (hnotNullHead := not_nullable_Pbase)
    (hnotNullTail := not_nullable_PbaseList1)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nTbaseList (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTbaseList) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTbaseList) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTbaseList)
    (hfringe : realFringe (mkNd (mkNT .nTbaseList) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTbaseList) id)
      (.success sfx [mkNd (mkNT .nTbaseList) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TbaseList
  have hprod : subs.map treeHead = [] ∨
      subs.map treeHead =
        [.nt (mkNT .nPTbase), .nt (mkNT .nTbaseList)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nTbaseList) =
      pegfCml (tryCml (seqlCml [pnt .nPTbase, pnt .nTbaseList] id))
        (bindNT .nTbaseList) :=
    holFapply_of_lookup cmlPEG_rules_nTbaseList
  refine complete_pegf_try_nt_nt_case (Head := .nPTbase)
    (Tail := .nTbaseList) (N := .nTbaseList)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hHeadMemG := by ntsMem)
    (hsubTail := subset_rfl)
    (hHeadStop := by simp [stoppers])
    (hstopNotin := by
      intro t ht hmem
      rw [firstSet_nPTbase []] at hmem
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_range] at hmem
      simp [stoppers] at ht
      tauto)
    (hnotPeg0Head := notPeg0_nPTbase)
    (hnotNullHead := not_nullable_PTbase)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

end Flapjack.CakeParser
