module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes

@[expose] public section

/-! Completeness cases for the type nonterminals of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem stoppers_nTypeList1_subset_nType :
    stoppers .nTypeList1 ⊆ stoppers .nType := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem stoppers_nType_subset_nPType :
    stoppers .nType ⊆ stoppers .nPType := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem stoppers_nPType_subset_nDType :
    stoppers .nPType ⊆ stoppers .nDType := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem comma_mem_stoppers_nType :
    (.commaT : Token) ∈ stoppers .nType := by
  have hnot : (.commaT : Token) ∉ firstSet cmlG [.nt (mkNT .nTyOp)] := by
    rw [firstSet_nTyOp []]
    simp [Set.mem_union, Set.mem_range]
  simp [stoppers, hnot]

private theorem comma_notin_stoppers_nTypeList1 :
    (.commaT : Token) ∉ stoppers .nTypeList1 := by
  simp [stoppers]

private theorem comma_mem_stoppers_nPType :
    (.commaT : Token) ∈ stoppers .nPType := by
  have hnot : (.commaT : Token) ∉ firstSet cmlG [.nt (mkNT .nTyOp)] := by
    rw [firstSet_nTyOp []]
    simp [Set.mem_union, Set.mem_range]
  simp [stoppers, hnot]

private theorem comma_notin_stoppers_nTypeList2 :
    (.commaT : Token) ∉ stoppers .nTypeList2 := by
  simp [stoppers]

private theorem arrow_mem_stoppers_nPType :
    (.arrowT : Token) ∈ stoppers .nPType := by
  have hnot : (.arrowT : Token) ∉ firstSet cmlG [.nt (mkNT .nTyOp)] := by
    rw [firstSet_nTyOp []]
    simp [Set.mem_union, Set.mem_range]
  simp [stoppers, hnot]

private theorem arrow_notin_stoppers_nType :
    (.arrowT : Token) ∉ stoppers .nType := by
  simp [stoppers]

private theorem star_mem_stoppers_nDType :
    (.starT : Token) ∈ stoppers .nDType := by
  have hnot : (.starT : Token) ∉ firstSet cmlG [.nt (mkNT .nTyOp)] := by
    rw [firstSet_nTyOp []]
    simp [Set.mem_union, Set.mem_range]
  simpa [stoppers] using hnot

private theorem star_notin_stoppers_nPType :
    (.starT : Token) ∉ stoppers .nPType := by
  simp [stoppers]

theorem complete_nTypeList2 (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTypeList2) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTypeList2) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList2)
    (hfringe : realFringe (mkNd (mkNT .nTypeList2) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTypeList2) id)
      (.success sfx [mkNd (mkNT .nTypeList2) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TypeList2
  have hprod : subs.map treeHead =
      [.nt (mkNT .nType), .tok .commaT, .nt (mkNT .nTypeList1)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nTypeList2) =
      seqlCml [pnt .nType, tokeq .commaT, pnt .nTypeList1]
        (bindNT .nTypeList2) := by
    rw [holFapply_of_lookup cmlPEG_rules_nTypeList2, nTypeList2Rule_unfold]
  exact complete_fixedSep_case (Head := .nType) (Inner := .nTypeList1)
    (N := .nTypeList2) (sep := .commaT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomInner := by complete_dom)
    (hsubInner := by
      intro tk ht
      simp [stoppers] at ht ⊢
      tauto)
    (hsepHead := comma_mem_stoppers_nType)
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nTypeList1 (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTypeList1) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTypeList1) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList1)
    (hfringe : realFringe (mkNd (mkNT .nTypeList1) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTypeList1) id)
      (.success sfx [mkNd (mkNT .nTypeList1) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TypeList1
  have hprod : subs.map treeHead = [.nt (mkNT .nType)] ∨
      subs.map treeHead =
        [.nt (mkNT .nType), .tok .commaT, .nt (mkNT .nTypeList1)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nTypeList1) =
      seqlCml [pnt .nType,
        tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
        (bindNT .nTypeList1) := by
    rw [holFapply_of_lookup cmlPEG_rules_nTypeList1, nTypeList1Rule_unfold]
  exact complete_trySep_case (Head := .nType) (Tail := .nTypeList1)
    (N := .nTypeList1) (sep := .commaT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := stoppers_nTypeList1_subset_nType)
    (hsubTail := subset_rfl)
    (hsepHead := comma_mem_stoppers_nType)
    (hsepNot := comma_notin_stoppers_nTypeList1)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nType (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nType) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nType) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType)
    (hfringe : realFringe (mkNd (mkNT .nType) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nType) id)
      (.success sfx [mkNd (mkNT .nType) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Type
  have hprod : subs.map treeHead = [.nt (mkNT .nPType)] ∨
      subs.map treeHead =
        [.nt (mkNT .nPType), .tok .arrowT, .nt (mkNT .nType)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nType) =
      seqlCml [pnt .nPType,
        tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
        (bindNT .nType) := by
    rw [holFapply_of_lookup cmlPEG_rules_nType, nTypeRule_unfold]
  exact complete_trySep_case (Head := .nPType) (Tail := .nType)
    (N := .nType) (sep := .arrowT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := stoppers_nType_subset_nPType)
    (hsubTail := subset_rfl)
    (hsepHead := arrow_mem_stoppers_nPType)
    (hsepNot := arrow_notin_stoppers_nType)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nPType (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPType) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPType) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType)
    (hfringe : realFringe (mkNd (mkNT .nPType) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPType) id)
      (.success sfx [mkNd (mkNT .nPType) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PType
  have hprod : subs.map treeHead = [.nt (mkNT .nDType)] ∨
      subs.map treeHead =
        [.nt (mkNT .nDType), .tok .starT, .nt (mkNT .nPType)] := by
    simpa [or_comm] using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPType) =
      seqlCml [pnt .nDType,
        tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
        (bindNT .nPType) := by
    rw [holFapply_of_lookup cmlPEG_rules_nPType, nPTypeRule_unfold]
  exact complete_trySep_case (Head := .nDType) (Tail := .nPType)
    (N := .nPType) (sep := .starT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hsubHead := stoppers_nPType_subset_nDType)
    (hsubTail := subset_rfl)
    (hsepHead := star_mem_stoppers_nDType)
    (hsepNot := star_notin_stoppers_nPType)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

end Flapjack.CakeParser
