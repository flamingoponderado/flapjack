module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes

@[expose] public section

/-! Completeness cases for the declaration and list rules of `completeness`
in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

macro "list_side" : tactic => `(tactic| (
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]))

private theorem declTokensA_subset_stoppers_nDecl :
    ({.valT, .datatypeT, .funT, .semicolonT} : Set Token) ⊆
      stoppers .nDecl := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals list_side

private theorem declTokensB_subset_stoppers_nDecl :
    ({.exceptionT, .typeT, .localT, .structureT} : Set Token) ⊆
      stoppers .nDecl := by
  intro t ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl
  all_goals list_side

private theorem firstSet_nDecls_subset_stoppers_nDecl :
    firstSet cmlG [.nt (mkNT .nDecls)] ⊆ stoppers .nDecl := by
  intro t ht
  rw [firstSet_nDecls] at ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)

private theorem firstSet_nNonETop_subset_stoppers_nDecl :
    firstSet cmlG [.nt (mkNT .nNonETopLevelDecs)] ⊆ stoppers .nDecl := by
  intro t ht
  rw [firstSet_nNonETopLevelDecs] at ht
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensA_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)
  · exact declTokensB_subset_stoppers_nDecl (by simp)

private theorem complete_recList_case
    (Head Tail N : Nonterminal)
    (hdomN : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      choicelCml [
        seqlCml [pnt Head, pnt N] (bindNT N),
        seqlCml [tokeq .semicolonT, pnt Tail] (bindNT N),
        pegfCml (.empty []) (bindNT N)])
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hnotNullHead : ¬ nullable cmlG [.nt (mkNT Head)])
    (hnotPeg0Head : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hmemHead : (.nt (mkNT Head) id) ∈ Gexprs cmlPEG)
    (hsubParentHead : stoppers N ⊆ stoppers Head)
    (hsubParentTail : stoppers N ⊆ stoppers Tail)
    (hfirstSelfHead : ∀ t, t ∈ firstSet cmlG [.nt (mkNT N)] →
      t ∈ stoppers Head)
    (hnotSemicolonHead :
      (.semicolonT : Token) ∉ firstSet cmlG [.nt (mkNT Head)])
    (hnotSemicolonStopper : (.semicolonT : Token) ∉ stoppers N)
    (hstopDisjointHead : ∀ t, t ∈ stoppers N →
      t ∉ firstSet cmlG [.nt (mkNT Head)])
    (hrankHead : ntRank (mkNT Head) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT Head), .nt (mkNT N)] ∨
      subs.map treeHead = [.tok .semicolonT, .nt (mkNT Tail)] ∨
      subs.map treeHead = []) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  have hfrflat : (subs.map realFringe).flatten = pfx.map CompleteTK := by
    simpa [realFringe_mkNd] using hfringe
  let alt1 : CmlRule := seqlCml [pnt Head, pnt N] (bindNT N)
  let alt2 : CmlRule := seqlCml [tokeq .semicolonT, pnt Tail] (bindNT N)
  let alt3 : CmlRule := pegfCml (.empty []) (bindNT N)
  have hruleF' : holFapply cmlPEG.rules (mkNT N) =
      choicelCml [alt1, alt2, alt3] := by
    simpa [alt1, alt2, alt3] using hruleF
  have hlook := cmlPEG_lookup_of_holFapply hdomN hruleF'
  rcases hprod with hprod | hprod | hprod
  · obtain ⟨xHead, xs, rfl, hheadHead, hmap1⟩ := children_cons hprod
    obtain ⟨xSelf, zs, rfl, hheadSelf, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst hzs
    have hvalidHead : validLptree cmlG xHead := hchildren xHead (by simp)
    have hvalidSelf : validLptree cmlG xSelf := hchildren xSelf (by simp)
    have hfrEq : realFringe xHead ++ realFringe xSelf = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨pHead, pSelf, hpHead, hfrHead, hfrSelf⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe xHead) (realFringe xSelf)
        (by simpa [List.append_assoc] using hfrEq.symm)
    have hfringeHead : realFringe xHead = pHead.map CompleteTK := hfrHead.symm
    have hfringeSelf : realFringe xSelf = pSelf.map CompleteTK := hfrSelf.symm
    let parent : PT := mkNd (mkNT N) [xHead, xSelf]
    have hfringeParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa using hfringe
    have hfrParentEq : realFringe parent =
        realFringe xHead ++ realFringe xSelf := by
      rw [hfringeParent, hpHead, List.map_append, hfrHead, hfrSelf]
    have hrelHead : parsingRel xHead parent := by
      by_cases hSelfNil : pSelf = []
      · apply parsingRel_of_fringe_eq
        · rw [hfrParentEq]
          have hpSelfNil : realFringe xSelf = [] := by
            rw [hfringeSelf, hSelfNil]
            simp
          rw [hpSelfNil, List.append_nil]
        · rw [hheadHead]
          have hpar : treeHead parent = .nt (mkNT N) := treeHead_mkNd _ _
          rw [hpar]
          simp [parsingHeadRank, hrankHead]
      · apply parsingRel_of_extra_right (extra := realFringe xSelf)
          hfrParentEq
        intro hnil
        apply hSelfNil
        have hm : pSelf.map CompleteTK = [] := by
          rw [← hfringeSelf, hnil]
        exact List.map_eq_nil_iff.mp hm
    have hrelSelf : parsingRel xSelf parent := by
      apply parsingRel_of_extra_left (extra := realFringe xHead)
      · exact hfrParentEq
      · intro hnil
        have hpos := rfringe_length_not_nullable cmlG (.nt (mkNT Head)) xHead
          hnotNullHead (by simpa using hheadHead) hvalidHead
        rw [hnil] at hpos
        simp at hpos
    have hstopHeadChild : pSelf ++ sfx ≠ [] →
        (holHd (pSelf ++ sfx)).1 ∈ stoppers Head := by
      intro hne
      rcases pSelf with _ | ⟨⟨tk, lSelf⟩, tl⟩
      · have hs : sfx ≠ [] := by
          intro hs
          apply hne
          simp [hs]
        exact hsubParentHead (hstop hs)
      · have hfrSelfCons : realFringe xSelf =
            (Symbol.tok tk, lSelf) :: tl.map CompleteTK := by
          rw [hfringeSelf]
          simp [CompleteTK]
        have htkFirst : tk ∈ firstSet cmlG [.nt (mkNT N)] := by
          have h := rfirstSet_nonempty_fringe xSelf tk lSelf
            (tl.map CompleteTK) cmlG ⟨hfrSelfCons, hvalidSelf⟩
          rw [hheadSelf] at h
          exact h
        have hhead : (holHd (((tk, lSelf) :: tl) ++ sfx)).1 = tk := by
          simp [holHd]
        rw [hhead]
        exact hfirstSelfHead tk htkFirst
    have hHeadRaw := complete_child_auto parent xHead ih hrelHead Head
      hdomHead pHead (pSelf ++ sfx) hvalidHead (by simpa using hheadHead)
      hstopHeadChild hfringeHead
    obtain ⟨eoHead, hHeadRaw⟩ := hHeadRaw
    have hHeadEval : PegEval cmlPEG (pHead ++ (pSelf ++ sfx), pnt Head)
        (.success (pSelf ++ sfx) [xHead] eoHead) := by
      simpa [pnt] using hHeadRaw
    have hSelfRaw := complete_child_auto parent xSelf ih hrelSelf N hdomN
      pSelf sfx hvalidSelf (by simpa using hheadSelf) hstop hfringeSelf
    obtain ⟨eoSelf, hSelfRaw⟩ := hSelfRaw
    have hSelfEval : PegEval cmlPEG (pSelf ++ sfx, pnt N)
        (.success sfx [xSelf] eoSelf) := by
      simpa [pnt] using hSelfRaw
    have hSelfSeq := peg_seql_single_success cmlPEG (pnt N) id hSelfEval
    have hAll := peg_seql_cons_success cmlPEG (pnt Head) [pnt N]
      (bindNT N) hHeadEval hSelfSeq
    have hInput : pfx ++ sfx = pHead ++ (pSelf ++ sfx) := by
      rw [hpHead]
      simp [List.append_assoc]
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT N) [xHead, xSelf]] none) := by
      dsimp [alt1]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd] using hAll
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2, alt3] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alt1, alt2, alt3, List.cons_append, List.nil_append] using hChoice
  · obtain ⟨sp, xs, rfl, hheadSp, hmap1⟩ := children_cons hprod
    obtain ⟨xTail, zs, rfl, hheadTail, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst hzs
    have hvalidTail : validLptree cmlG xTail := hchildren xTail (by simp)
    have hfrEq : realFringe sp ++ realFringe xTail = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨pTok, pTail, hpTok, hfrTok, hfrTail⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe xTail)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨lSp, rfl, hpTokEq⟩ := leaf_of_head_tok hheadSp hfrTok.symm
    have hpfx : pfx = (.semicolonT, lSp) :: pTail := by
      rw [hpTok, hpTokEq]
      rfl
    let parent : PT := mkNd (mkNT N)
      [.leaf (.tok .semicolonT, lSp), xTail]
    have hfringeParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa using hfringe
    have hfrParentEq : realFringe parent =
        (Symbol.tok .semicolonT, lSp) :: realFringe xTail := by
      rw [hfringeParent, hpfx]
      simp [CompleteTK, hfrTail]
    have hrelTail : parsingRel xTail parent := by
      apply parsingRel_of_extra_left (extra :=
        [(Symbol.tok .semicolonT, lSp)])
      · exact hfrParentEq
      · simp
    have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
      fun hne => hsubParentTail (hstop hne)
    have hTailRaw := complete_child_auto parent xTail ih hrelTail Tail
      hdomTail pTail sfx hvalidTail (by simpa using hheadTail)
      hstopTail hfrTail.symm
    obtain ⟨eoTail, hTailRaw⟩ := hTailRaw
    have hTailEval : PegEval cmlPEG (pTail ++ sfx, pnt Tail)
        (.success sfx [xTail] eoTail) := by
      simpa [pnt] using hTailRaw
    have hTok : PegEval cmlPEG
        (((.semicolonT, lSp) :: (pTail ++ sfx)), tokeq .semicolonT)
        (.success (pTail ++ sfx) (mktokLf (.semicolonT, lSp)) none) :=
      pegEval_tokeq_self cmlPEG .semicolonT lSp (pTail ++ sfx)
    have hTailSeq := peg_seql_single_success cmlPEG (pnt Tail) id hTailEval
    have hAll := peg_seql_cons_success cmlPEG (tokeq .semicolonT)
      [pnt Tail] (bindNT N) hTok hTailSeq
    have hInput : pfx ++ sfx =
        (.semicolonT, lSp) :: (pTail ++ sfx) := by
      rw [hpfx]
      simp
    have hAlt2 : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.success sfx [mkNd (mkNT N)
          [.leaf (.tok .semicolonT, lSp), xTail]] none) := by
      dsimp [alt2]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
    have hHeadFail : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, pnt Head)
        (.failure fl fe) := by
      obtain ⟨fl, fe, hf⟩ := nt_failure_of_notin Head hnotPeg0Head hmemHead
        (((.semicolonT, lSp) :: (pTail ++ sfx)))
        (by
          intro _ hmem
          exact hnotSemicolonHead hmem)
      refine ⟨fl, fe, ?_⟩
      rw [hInput]
      simpa [pnt] using hf
    obtain ⟨fl, fe, hHeadFail⟩ := hHeadFail
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure fl fe) := by
      dsimp [alt1]
      exact peg_seql_cons_failure_of_head cmlPEG (pnt Head)
        [pnt N] (bindNT N) hHeadFail
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3] (by
        intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact ⟨fl, fe, hAlt1Fail⟩) hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alt1, alt2, alt3, List.cons_append, List.nil_append] using hChoice
  · have hsubs : subs = [] := children_nil hprod
    subst hsubs
    have hpfxNil : pfx = [] := by
      have hm : pfx.map CompleteTK = [] := by
        have h := hfringe
        rw [realFringe_mkNd] at h
        simpa using h.symm
      exact List.map_eq_nil_iff.mp hm
    have hHeadFail : ∃ fl fe, PegEval cmlPEG (sfx, pnt Head)
        (.failure fl fe) := by
      obtain ⟨fl, fe, hf⟩ := nt_failure_of_notin Head hnotPeg0Head hmemHead
        sfx (by
          intro hne hmem
          exact hstopDisjointHead (holHd sfx).1 (hstop hne) hmem)
      exact ⟨fl, fe, by simpa [pnt] using hf⟩
    obtain ⟨flHead, feHead, hHeadFail⟩ := hHeadFail
    have hAlt1Fail : PegEval cmlPEG (sfx, alt1)
        (.failure flHead feHead) := by
      dsimp [alt1]
      exact peg_seql_cons_failure_of_head cmlPEG (pnt Head)
        [pnt N] (bindNT N) hHeadFail
    have hSemiFail : ∃ fl fe,
        PegEval cmlPEG (sfx, tokeq .semicolonT) (.failure fl fe) := by
      cases sfx with
      | nil =>
        exact ⟨eof, cmlPEG.tokEof,
          pegEval_tokeq_failure_nil cmlPEG .semicolonT⟩
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hmem : tk ∈ stoppers N := by simpa [holHd] using hstop (by simp)
        have hne : tk ≠ .semicolonT := by
          intro heq
          apply hnotSemicolonStopper
          rwa [← heq]
        exact ⟨l, cmlPEG.tokFalse,
          pegEval_tokeq_failure_ne (G := cmlPEG) .semicolonT hne⟩
    obtain ⟨flSemi, feSemi, hSemiFail⟩ := hSemiFail
    have hAlt2Fail : PegEval cmlPEG (sfx, alt2)
        (.failure flSemi feSemi) := by
      dsimp [alt2]
      exact peg_seql_cons_failure_of_head cmlPEG (tokeq .semicolonT)
        [pnt Tail] (bindNT N) hSemiFail
    have hAlt3 : PegEval cmlPEG (sfx, alt3)
        (.success sfx [mkNd (mkNT N) []] none) := by
      dsimp [alt3]
      rw [peg_pegf_success_iff]
      refine ⟨[], none, ?_, ?_, rfl⟩
      · exact (peg_eval_empty cmlPEG sfx [] (.success sfx [] none)).mpr rfl
      · simp [bindNT, bindNT0, mkNd]
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨flHead, feHead, hAlt1Fail⟩
        · exact ⟨flSemi, feSemi, hAlt2Fail⟩) hAlt3
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hpfxNil, List.nil_append]
    simpa [alt1, alt2, alt3, List.cons_append, List.nil_append] using hChoice

theorem complete_nDecls (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nDecls) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nDecls) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDecls)
    (hfringe : realFringe (mkNd (mkNT .nDecls) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDecls) id)
      (.success sfx [mkNd (mkNT .nDecls) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Decls
  have hprod : subs.map treeHead = [.nt (mkNT .nDecl), .nt (mkNT .nDecls)] ∨
      subs.map treeHead = [.tok .semicolonT, .nt (mkNT .nDecls)] ∨
      subs.map treeHead = [] := by
    simpa using hprodF
  refine complete_recList_case .nDecl .nDecls .nDecls
    (hdomN := by complete_dom)
    (hruleF := by
      simpa using (holFapply_of_lookup cmlPEG_rules_nDecls))
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hnotNullHead := not_nullable_Decl) (hnotPeg0Head := notPeg0_nDecl)
    (hmemHead := by ntsMem)
    (hsubParentHead := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto)
    (hsubParentTail := subset_rfl)
    (hfirstSelfHead := firstSet_nDecls_subset_stoppers_nDecl)
    (hnotSemicolonHead := by simp [firstSet_nDecl])
    (hnotSemicolonStopper := by simp [stoppers])
    (hstopDisjointHead := by
      intro t ht hmem
      simp [stoppers, firstSet_nDecl] at ht hmem
      tauto)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nLetDecs (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nLetDecs) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nLetDecs) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nLetDecs)
    (hfringe : realFringe (mkNd (mkNT .nLetDecs) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nLetDecs) id)
      (.success sfx [mkNd (mkNT .nLetDecs) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_LetDecs
  have hprod : subs.map treeHead = [.nt (mkNT .nLetDec), .nt (mkNT .nLetDecs)] ∨
      subs.map treeHead = [.tok .semicolonT, .nt (mkNT .nLetDecs)] ∨
      subs.map treeHead = [] := by
    simpa using hprodF
  refine complete_recList_case .nLetDec .nLetDecs .nLetDecs
    (hdomN := by complete_dom)
    (hruleF := by
      simpa using (holFapply_of_lookup cmlPEG_rules_nLetDecs))
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hnotNullHead := not_nullable_LetDec) (hnotPeg0Head := notPeg0_nLetDec)
    (hmemHead := by ntsMem)
    (hsubParentHead := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto)
    (hsubParentTail := subset_rfl)
    (hfirstSelfHead := by
      intro t ht
      rw [firstSet_nLetDecs] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl
      all_goals list_side)
    (hnotSemicolonHead := by simp [firstSet_nLetDec])
    (hnotSemicolonStopper := by simp [stoppers])
    (hstopDisjointHead := by
      intro t ht hmem
      simp [stoppers, firstSet_nLetDec] at ht hmem
      tauto)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nSpecLineList (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nSpecLineList) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nSpecLineList) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nSpecLineList)
    (hfringe : realFringe (mkNd (mkNT .nSpecLineList) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nSpecLineList) id)
      (.success sfx [mkNd (mkNT .nSpecLineList) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_SpecLineList
  have hprod : subs.map treeHead =
      [.nt (mkNT .nSpecLine), .nt (mkNT .nSpecLineList)] ∨
      subs.map treeHead = [.tok .semicolonT, .nt (mkNT .nSpecLineList)] ∨
      subs.map treeHead = [] := by
    simpa using hprodF
  refine complete_recList_case .nSpecLine .nSpecLineList .nSpecLineList
    (hdomN := by complete_dom)
    (hruleF := by
      simpa using (holFapply_of_lookup cmlPEG_rules_nSpecLineList))
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hnotNullHead := not_nullable_SpecLine)
    (hnotPeg0Head := notPeg0_nSpecLine)
    (hmemHead := by ntsMem)
    (hsubParentHead := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto)
    (hsubParentTail := subset_rfl)
    (hfirstSelfHead := by
      intro t ht
      rw [firstSet_nSpecLineList] at ht
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl
      all_goals list_side)
    (hnotSemicolonHead := by simp [firstSet_nSpecLine])
    (hnotSemicolonStopper := by simp [stoppers])
    (hstopDisjointHead := by
      intro t ht hmem
      simp [stoppers, firstSet_nSpecLine] at ht hmem
      tauto)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nNonETopLevelDecs (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nNonETopLevelDecs) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nNonETopLevelDecs) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nNonETopLevelDecs)
    (hfringe : realFringe (mkNd (mkNT .nNonETopLevelDecs) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nNonETopLevelDecs) id)
      (.success sfx [mkNd (mkNT .nNonETopLevelDecs) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_NonETopLevelDecs
  have hprod : subs.map treeHead =
      [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] ∨
      subs.map treeHead =
        [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨
      subs.map treeHead = [] := by
    simpa using hprodF
  refine complete_recList_case .nDecl .nTopLevelDecs .nNonETopLevelDecs
    (hdomN := by complete_dom)
    (hruleF := by
      simpa using (holFapply_of_lookup cmlPEG_rules_nNonETopLevelDecs))
    (hdomHead := by complete_dom) (hdomTail := by complete_dom)
    (hnotNullHead := not_nullable_Decl) (hnotPeg0Head := notPeg0_nDecl)
    (hmemHead := by ntsMem)
    (hsubParentHead := by
      intro t ht
      simp [stoppers] at ht)
    (hsubParentTail := by
      intro t ht
      simp [stoppers] at ht ⊢)
    (hfirstSelfHead := firstSet_nNonETop_subset_stoppers_nDecl)
    (hnotSemicolonHead := by simp [firstSet_nDecl])
    (hnotSemicolonStopper := by simp [stoppers])
    (hstopDisjointHead := by
      intro t ht
      simp [stoppers] at ht)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

private theorem mem_Gexprs_nE_top :
    (.nt (mkNT .nE) id) ∈ Gexprs cmlPEG := by
  let rule : CmlRule := choicelCml [
    seqlCml [pnt .nE, tokeq .semicolonT, pnt .nTopLevelDecs]
      (bindNT .nTopLevelDecs),
    seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs),
    seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs),
    pegfCml (.empty []) (bindNT .nTopLevelDecs)]
  have hlook : cmlPEG.rules.lookup (mkNT .nTopLevelDecs) = some rule := by
    simpa [rule] using cmlPEG_rules_nTopLevelDecs
  refine mem_Gexprs_of_lookup_subexprs hlook ?_
  simp [rule, subexprs, choicelCml, seqlCml, pegfCml, pnt]

private theorem mem_Gexprs_nDecl_top :
    (.nt (mkNT .nDecl) id) ∈ Gexprs cmlPEG := by
  let rule : CmlRule := choicelCml [
    seqlCml [pnt .nE, tokeq .semicolonT, pnt .nTopLevelDecs]
      (bindNT .nTopLevelDecs),
    seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs),
    seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs),
    pegfCml (.empty []) (bindNT .nTopLevelDecs)]
  have hlook : cmlPEG.rules.lookup (mkNT .nTopLevelDecs) = some rule := by
    simpa [rule] using cmlPEG_rules_nTopLevelDecs
  refine mem_Gexprs_of_lookup_subexprs hlook ?_
  simp [rule, subexprs, choicelCml, seqlCml, pegfCml, pnt]

private theorem firstSet_nDecl_notin_nE {tk : Token}
    (h : tk ∈ firstSet cmlG [.nt (mkNT .nDecl)]) :
    tk ∉ firstSet cmlG [.nt (mkNT .nE)] := by
  rw [firstSet_nDecl] at h
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  intro hE
  rw [firstSet_nE, firstSet_nEbase, firstSet_nFQV, firstSet_nV,
    firstSet_nEliteral, firstSet_nConstructorName] at hE
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at hE

theorem complete_nTopLevelDecs (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTopLevelDecs) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTopLevelDecs) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTopLevelDecs)
    (hfringe : realFringe (mkNd (mkNT .nTopLevelDecs) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTopLevelDecs) id)
      (.success sfx [mkNd (mkNT .nTopLevelDecs) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TopLevelDecs
  have hprod : subs.map treeHead =
      [.nt (mkNT .nE), .tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨
      subs.map treeHead =
        [.nt (mkNT .nDecl), .nt (mkNT .nNonETopLevelDecs)] ∨
      subs.map treeHead = [.tok .semicolonT, .nt (mkNT .nTopLevelDecs)] ∨
      subs.map treeHead = [] := by
    simpa using hprodF
  let altE : CmlRule :=
    seqlCml [pnt .nE, tokeq .semicolonT, pnt .nTopLevelDecs]
      (bindNT .nTopLevelDecs)
  let altDecl : CmlRule :=
    seqlCml [pnt .nDecl, pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs)
  let altSemi : CmlRule :=
    seqlCml [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs)
  let altEmpty : CmlRule := pegfCml (.empty []) (bindNT .nTopLevelDecs)
  let alts : List CmlRule := [altE, altDecl, altSemi, altEmpty]
  have hruleF : holFapply cmlPEG.rules (mkNT .nTopLevelDecs) =
      choicelCml alts := by
    simpa [alts, altE, altDecl, altSemi, altEmpty] using
      (holFapply_of_lookup cmlPEG_rules_nTopLevelDecs)
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  have hmemE := mem_Gexprs_nE_top
  have hmemDecl := mem_Gexprs_nDecl_top
  have hsfx : sfx = [] := by
    cases sfx with
    | nil => rfl
    | cons hd tl =>
      have hm := hstop (by simp)
      simp [stoppers] at hm
  have hsemiNotE : (.semicolonT : Token) ∉ firstSet cmlG [.nt (mkNT .nE)] := by
    rw [firstSet_nE, firstSet_nEbase, firstSet_nFQV, firstSet_nV,
      firstSet_nEliteral, firstSet_nConstructorName]
    simp
  have hsemiNotDecl :
      (.semicolonT : Token) ∉ firstSet cmlG [.nt (mkNT .nDecl)] := by
    rw [firstSet_nDecl]
    simp
  rcases hprod with hprod | hprod | hprod | hprod
  · obtain ⟨eo, hAlt⟩ := eval_fixedSep_case_alt (N := .nTopLevelDecs)
      (Head := .nE) (Inner := .nTopLevelDecs) (sep := .semicolonT)
      (hdomHead := by complete_dom) (hdomInner := by complete_dom)
      (hsubInner := subset_rfl)
      (hsepHead := by list_side)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG altE
      [altDecl, altSemi, altEmpty] hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst hzs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe x ++ realFringe y = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨pX, pY, hpfx, hfrx, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe x) (realFringe y)
        hfrEq.symm
    have hfrParentEq : realFringe (mkNd (mkNT .nTopLevelDecs) [x, y]) =
        realFringe x ++ realFringe y := by
      simp [realFringe_mkNd]
    have hxpos : 0 < (realFringe x).length :=
      rfringe_length_not_nullable cmlG (.nt (mkNT .nDecl)) x
        not_nullable_Decl (by simpa using hheadx) hvalidx
    have hxne : realFringe x ≠ [] := by
      intro h
      rw [h] at hxpos
      simp at hxpos
    have hrelx : parsingRel x (mkNd (mkNT .nTopLevelDecs) [x, y]) := by
      by_cases hpYnil : pY = []
      · apply parsingRel_of_fringe_eq
        · rw [hfrParentEq]
          have hynil : realFringe y = [] := by
            rw [← hfry, hpYnil]
            simp
          rw [hynil, List.append_nil]
        · rw [hheadx]
          have hpar : treeHead (mkNd (mkNT .nTopLevelDecs) [x, y]) =
              .nt (mkNT .nTopLevelDecs) := treeHead_mkNd _ _
          rw [hpar]
          simp [parsingHeadRank, ntRank]
      · apply parsingRel_of_extra_right (extra := realFringe y)
          hfrParentEq
        intro hnil
        apply hpYnil
        have hmap : pY.map CompleteTK = [] := by
          rw [hfry, hnil]
        exact List.map_eq_nil_iff.mp hmap
    have hrely : parsingRel y (mkNd (mkNT .nTopLevelDecs) [x, y]) := by
      apply parsingRel_of_extra_left (extra := realFringe x) hfrParentEq
      intro hnil
      exact hxne hnil
    have hstopX : (pY ++ sfx) ≠ [] →
        (holHd (pY ++ sfx)).1 ∈ stoppers .nDecl := by
      intro hne
      cases pY with
      | nil =>
        rw [hsfx] at hne
        exact (hne rfl).elim
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hfrY : realFringe y =
            (Symbol.tok tk, l) :: tl.map CompleteTK := by
          rw [← hfry]
          simp [CompleteTK]
        have hmem := rfirstSet_nonempty_fringe y tk l (tl.map CompleteTK)
          cmlG ⟨hfrY, hvalidy⟩
        rw [hheady] at hmem
        have hhead : (holHd (((tk, l) :: tl) ++ sfx)).1 = tk := by
          simp [holHd]
        rw [hhead]
        exact firstSet_nNonETop_subset_stoppers_nDecl hmem
    have hxRaw := complete_child_auto (mkNd (mkNT .nTopLevelDecs) [x, y])
      x ih hrelx .nDecl (by complete_dom) pX (pY ++ sfx) hvalidx
      (by simpa using hheadx) hstopX hfrx.symm
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (pX ++ (pY ++ sfx), pnt .nDecl)
        (.success (pY ++ sfx) [x] eoX) := by
      simpa [pnt] using hxRaw
    have hstopY : sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nNonETopLevelDecs := by
      intro hne
      rw [hsfx] at hne
      exact (hne rfl).elim
    have hyRaw := complete_child_auto (mkNd (mkNT .nTopLevelDecs) [x, y])
      y ih hrely .nNonETopLevelDecs (by complete_dom) pY sfx hvalidy
      (by simpa using hheady) hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nNonETopLevelDecs)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hySeq := peg_seql_single_success cmlPEG (pnt .nNonETopLevelDecs)
      id hyEval
    have hAll := peg_seql_cons_success cmlPEG (pnt .nDecl)
      [pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs) hxEval hySeq
    have hAltDecl : PegEval cmlPEG (pfx ++ sfx, altDecl)
        (.success sfx [mkNd (mkNT .nTopLevelDecs) [x, y]] none) := by
      dsimp [altDecl]
      have hinput : pfx ++ sfx = pX ++ (pY ++ sfx) := by
        rw [hpfx]
        simp [List.append_assoc]
      rw [hinput]
      simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll
    have hxpos' : 0 < pX.length := by
      have h := hxpos
      rw [← hfrx, List.length_map] at h
      exact h
    have hAltEFailEx : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, altE)
        (.failure fl fe) := by
      cases pX with
      | nil => simp at hxpos'
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hfrCons : realFringe x =
            (Symbol.tok tk, l) :: tl.map CompleteTK := by
          rw [← hfrx]
          simp [CompleteTK]
        have hfirst : tk ∈ firstSet cmlG [.nt (mkNT .nDecl)] := by
          have h := rfirstSet_nonempty_fringe x tk l (tl.map CompleteTK)
            cmlG ⟨hfrCons, hvalidx⟩
          rwa [hheadx] at h
        have hnotE := firstSet_nDecl_notin_nE hfirst
        have hpfx2 : pfx = (tk, l) :: (tl ++ pY) := by
          rw [hpfx]
          simp [List.cons_append]
        obtain ⟨fl, fe, hfail⟩ := seql_pnt_fail_of_notin
          (N := .nE) (tk := tk) (l := l) (rest := (tl ++ pY) ++ sfx)
          (tl := [tokeq .semicolonT, pnt .nTopLevelDecs])
          (f := bindNT .nTopLevelDecs) hnotE notPeg0_nE hmemE
        refine ⟨fl, fe, ?_⟩
        simpa [altE, hpfx2, List.cons_append, List.append_assoc] using hfail
    obtain ⟨flE, feE, hAltEFail⟩ := hAltEFailEx
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [altE] altDecl [altSemi, altEmpty] (by
        intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact ⟨flE, feE, hAltEFail⟩) hAltDecl
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nTopLevelDecs)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nTopLevelDecs)
      (N1 := .nTopLevelDecs) (tok1 := .semicolonT)
      (hdom1 := by complete_dom) (hsubN1 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨flE, feE, hfailE⟩ := seql_pnt_fail_of_notin
      (N := .nE) (tk := .semicolonT) (l := l) (rest := rest ++ sfx)
      (tl := [tokeq .semicolonT, pnt .nTopLevelDecs])
      (f := bindNT .nTopLevelDecs) hsemiNotE notPeg0_nE hmemE
    have hAltEFail : PegEval cmlPEG (pfx ++ sfx, altE)
        (.failure flE feE) := by
      simpa [altE, hpfx, List.cons_append] using hfailE
    obtain ⟨flD, feD, hfailD⟩ := seql_pnt_fail_of_notin
      (N := .nDecl) (tk := .semicolonT) (l := l) (rest := rest ++ sfx)
      (tl := [pnt .nNonETopLevelDecs]) (f := bindNT .nTopLevelDecs)
      hsemiNotDecl notPeg0_nDecl hmemDecl
    have hAltDeclFail : PegEval cmlPEG (pfx ++ sfx, altDecl)
        (.failure flD feD) := by
      simpa [altDecl, hpfx, List.cons_append] using hfailD
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [altE, altDecl] altSemi [altEmpty] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨flE, feE, hAltEFail⟩
        · exact ⟨flD, feD, hAltDeclFail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · have hsubs : subs = [] := children_nil hprod
    subst hsubs
    have hmap : pfx.map CompleteTK = [] := by
      have h := hfringe
      rw [realFringe_mkNd] at h
      simpa using h.symm
    have hpfx : pfx = [] := List.map_eq_nil_iff.mp hmap
    have hInput : pfx ++ sfx = [] := by
      simp [hpfx, hsfx]
    have hAltEmpty : PegEval cmlPEG (pfx ++ sfx, altEmpty)
        (.success sfx [mkNd (mkNT .nTopLevelDecs) []] none) := by
      dsimp [altEmpty]
      rw [peg_pegf_success_iff]
      refine ⟨[], none, ?_, ?_, rfl⟩
      · rw [hInput, hsfx]
        exact (peg_eval_empty cmlPEG [] [] (.success [] [] none)).mpr rfl
      · simp [bindNT, bindNT0, mkNd, mkNT]
    obtain ⟨flE, feE, hNilE⟩ := notPeg0PegEvalNilNone
      (.nt (mkNT .nE) id) cmlPEG ⟨notPeg0_nE, hmemE, PEG_wellformed⟩
    have hpfailE : PegEval cmlPEG ([], pnt .nE) (.failure flE feE) := by
      simpa [pnt] using hNilE
    have hAltEFail : PegEval cmlPEG (pfx ++ sfx, altE)
        (.failure flE feE) := by
      rw [hInput]
      dsimp [altE]
      exact peg_seql_cons_failure_of_head cmlPEG (pnt .nE)
        [tokeq .semicolonT, pnt .nTopLevelDecs] (bindNT .nTopLevelDecs)
        hpfailE
    obtain ⟨flD, feD, hNilD⟩ := notPeg0PegEvalNilNone
      (.nt (mkNT .nDecl) id) cmlPEG ⟨notPeg0_nDecl, hmemDecl, PEG_wellformed⟩
    have hpfailD : PegEval cmlPEG ([], pnt .nDecl) (.failure flD feD) := by
      simpa [pnt] using hNilD
    have hAltDeclFail : PegEval cmlPEG (pfx ++ sfx, altDecl)
        (.failure flD feD) := by
      rw [hInput]
      dsimp [altDecl]
      exact peg_seql_cons_failure_of_head cmlPEG (pnt .nDecl)
        [pnt .nNonETopLevelDecs] (bindNT .nTopLevelDecs) hpfailD
    have hAltSemiFail : PegEval cmlPEG (pfx ++ sfx, altSemi)
        (.failure eof cmlPEG.tokEof) := by
      rw [hInput]
      dsimp [altSemi]
      exact peg_seql_cons_failure_of_head cmlPEG (tokeq .semicolonT)
        [pnt .nTopLevelDecs] (bindNT .nTopLevelDecs)
        (pegEval_tokeq_failure_nil cmlPEG .semicolonT)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [altE, altDecl, altSemi] altEmpty [] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨flE, feE, hAltEFail⟩
        · exact ⟨flD, feD, hAltDeclFail⟩
        · exact ⟨eof, cmlPEG.tokEof, hAltSemiFail⟩) hAltEmpty
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice

end Flapjack.CakeParser
