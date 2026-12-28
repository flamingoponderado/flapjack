module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes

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

end Flapjack.CakeParser
