module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.TypeMonoCore

@[expose] public section

/-! Completeness cases for the base/type and structure rules of
`completeness` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private noncomputable def nTbaseAlt1 : CmlRule :=
  seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase)

private noncomputable def nTbaseAlt2 : CmlRule :=
  seqlCml [tokeq .lparT, pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
    (bindNT .nTbase)

private noncomputable def nTbaseAlt3 : CmlRule :=
  .tok isTyvarT (fun t => bindNT .nTbase (mktokLf t))

private noncomputable def nTbaseAlt4 : CmlRule :=
  pegfCml (pnt .nTyOp) (bindNT .nTbase)

private theorem nTbaseAlt1_fail_of_type
    (l0 : Locs) {i1 : List (Token × Locs)} {cl : Locs}
    {iComma : List (Token × Locs)} {rhT : List CmlPT}
    {eoT : Option (Locs × List HolChar)}
    (hType : PegEval cmlPEG (i1, .nt (mkNT .nType) id)
      (.success ((.commaT, cl) :: iComma) rhT eoT)) :
    PegEval cmlPEG ((.lparT, l0) :: i1,
      seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase))
      (.failure cl cmlPEG.tokFalse) := by
  have hTypePnt : PegEval cmlPEG (i1, pnt .nType)
      (.success ((.commaT, cl) :: iComma) rhT eoT) := by
    simpa [pnt] using hType
  have hrparFail : PegEval cmlPEG ((.commaT, cl) :: iComma, tokeq .rparT)
      (.failure cl cmlPEG.tokFalse) :=
    pegEval_tokeq_failure_ne (G := cmlPEG) .rparT (tk := .commaT)
      (l := cl) (rest := iComma) (by simp)
  have htailFail := peg_seql_cons_failure_of_tail (G := cmlPEG)
    (pnt .nType) [tokeq .rparT] id hTypePnt
    (peg_seql_single_failure (G := cmlPEG) (tokeq .rparT) id hrparFail)
  have hlp : PegEval cmlPEG ((.lparT, l0) :: i1, tokeq .lparT)
      (.success i1 (mktokLf (.lparT, l0)) none) :=
    pegEval_tokeq_self (G := cmlPEG) (.lparT) l0 i1
  simpa using
    (peg_seql_cons_failure_of_tail (G := cmlPEG) (tokeq .lparT)
      [pnt .nType, tokeq .rparT] (bindNT .nTbase) hlp htailFail)

private theorem comma_mem_stoppers_nType :
    (.commaT : Token) ∈ stoppers .nType := by
  have hnot : (.commaT : Token) ∉ firstSet cmlG [.nt (mkNT .nTyOp)] := by
    rw [firstSet_nTyOp []]
    simp [Set.mem_union, Set.mem_range]
  simp [stoppers, hnot]

theorem complete_nTbase (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTbase) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTbase)
    (hfringe : realFringe (mkNd (mkNT .nTbase) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTbase) id)
      (.success sfx [mkNd (mkNT .nTbase) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Tbase
  have hprod :
      (∃ m, subs.map treeHead = [.tok (.tyvarT m)]) ∨
      subs.map treeHead = [.nt (mkNT .nTyOp)] ∨
      subs.map treeHead =
        [.tok .lparT, .nt (mkNT .nTypeList2), .tok .rparT,
          .nt (mkNT .nTyOp)] ∨
      subs.map treeHead =
        [.tok .lparT, .nt (mkNT .nType), .tok .rparT] := by
    simpa using hprodF
  let alt1 : CmlRule := nTbaseAlt1
  let alt2 : CmlRule := nTbaseAlt2
  let alt3 : CmlRule := nTbaseAlt3
  let alt4 : CmlRule := nTbaseAlt4
  let alts : List CmlRule := [alt1, alt2, alt3, alt4]
  have hruleF : holFapply cmlPEG.rules (mkNT .nTbase) =
      choicelCml alts := by
    simpa [alts, alt1, alt2, alt3, alt4, nTbaseAlt1, nTbaseAlt2,
      nTbaseAlt3, nTbaseAlt4] using
      (holFapply_of_lookup cmlPEG_rules_nTbase).trans nTbaseRule_unfold
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with ⟨m, hprod⟩ | hprod | hprod | hprod
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isTyvarT (.tyvarT m) = true := by simp [isTyvarT]
    have hAlt3 : PegEval cmlPEG (((.tyvarT m, l) :: sfx), alt3)
        (.success sfx [mkNd (mkNT .nTbase)
          [.leaf (.tok (.tyvarT m), l)]] none) := by
      dsimp [alt3, nTbaseAlt3]
      simpa [mkNd] using eval_tok_bind_leaf .nTbase isTyvarT
        (.tyvarT m) l sfx hP
    have hne : (.tyvarT m : Token) ≠ .lparT := by simp
    have hAlt1Fail : PegEval cmlPEG (((.tyvarT m, l) :: sfx), alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1, nTbaseAlt1]
      exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := .tyvarT m)
        (l := l) (i := sfx) [pnt .nType, tokeq .rparT]
        (bindNT .nTbase) hne
    have hAlt2Fail : PegEval cmlPEG (((.tyvarT m, l) :: sfx), alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2, nTbaseAlt2]
      exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := .tyvarT m)
        (l := l) (i := sfx) [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
        (bindNT .nTbase) hne
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [alt4] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩) hAlt3
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts, List.cons_append, List.nil_append] using hChoice
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    have hrelx : parsingRel x (mkNd (mkNT .nTbase) [x]) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringex, hfringe]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, ntRank]
    have hxRaw := complete_child_auto (mkNd (mkNT .nTbase) [x])
      x ih hrelx .nTyOp (by complete_dom) pfx sfx hvalidx
      (by simpa using hheadx) (fun _ => by simp [stoppers]) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hAlt4 : PegEval cmlPEG (pfx ++ sfx, alt4)
        (.success sfx [mkNd (mkNT .nTbase) [x]] none) := by
      dsimp [alt4, nTbaseAlt4]
      rw [peg_pegf_success_iff]
      exact ⟨[x], eoX, by simpa [pnt] using hxRaw,
        by simp [bindNT, bindNT0, mkNd], rfl⟩
    have hpos : 0 < pfx.length := by
      have h := rfringe_length_not_nullable cmlG (.nt (mkNT .nTyOp)) x
        not_nullable_TyOp (by simpa using hheadx) hvalidx
      rw [hfringex, List.length_map] at h
      exact h
    cases pfx with
    | nil => simp at hpos
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hfrCons : realFringe x =
          (Symbol.tok tk, l) :: tl.map CompleteTK := by
        rw [hfringex]
        simp [CompleteTK]
      have hfirst : tk ∈ firstSet cmlG [.nt (mkNT .nTyOp)] := by
        have h := rfirstSet_nonempty_fringe x tk l (tl.map CompleteTK)
          cmlG ⟨hfrCons, hvalidx⟩
        rw [hheadx] at h
        exact h
      obtain ⟨hneLpar, hnotTyvar⟩ := firstSet_nTyOp_facts hfirst
      have hAlt1Fail : PegEval cmlPEG (((tk, l) :: tl) ++ sfx, alt1)
          (.failure l cmlPEG.tokFalse) := by
        dsimp [alt1, nTbaseAlt1]
        exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := tk)
          (l := l) (i := tl ++ sfx) [pnt .nType, tokeq .rparT]
          (bindNT .nTbase) hneLpar
      have hAlt2Fail : PegEval cmlPEG (((tk, l) :: tl) ++ sfx, alt2)
          (.failure l cmlPEG.tokFalse) := by
        dsimp [alt2, nTbaseAlt2]
        exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := tk)
          (l := l) (i := tl ++ sfx) [pnt .nTypeList2, tokeq .rparT,
            pnt .nTyOp] (bindNT .nTbase) hneLpar
      obtain ⟨fl3, fe3, hfail3⟩ := tok_bind_fail_pred .nTbase isTyvarT
        (tk := tk) (l := l) (rest := tl ++ sfx) hnotTyvar
      have hAlt3Fail : PegEval cmlPEG (((tk, l) :: tl) ++ sfx, alt3)
          (.failure fl3 fe3) := by
        dsimp [alt3, nTbaseAlt3]
        exact hfail3
      obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
        [alt1, alt2, alt3] alt4 [] (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl | rfl
          · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
          · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩
          · exact ⟨fl3, fe3, hAlt3Fail⟩) hAlt4
      refine ⟨eo, ?_⟩
      apply peg_nt_of_rule hlook
      simpa [alts] using hChoice
  · obtain ⟨sp0, xs1, rfl, hheadsp0, hmap1⟩ := children_cons hprod
    obtain ⟨l2t, xs2, rfl, hheadl2, hmap2⟩ := children_cons hmap1
    obtain ⟨sp2, xs3, rfl, hheadsp2, hmap3⟩ := children_cons hmap2
    obtain ⟨tyt, zs, rfl, hheadty, hmapzs⟩ := children_cons hmap3
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidL2 : validLptree cmlG l2t := hchildren l2t (by simp)
    have hvalidTy : validLptree cmlG tyt := hchildren tyt (by simp)
    have hfrEq : realFringe sp0 ++ realFringe l2t ++ realFringe sp2 ++
        realFringe tyt = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨p0, r1, hp0, hfr0, hR1⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp0)
        (realFringe l2t ++ realFringe sp2 ++ realFringe tyt)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨l0, rfl, hp0eq⟩ := leaf_of_head_tok hheadsp0 hfr0.symm
    obtain ⟨pL2, r2, hpR1, hfrL2, hR2⟩ :=
      map_eq_append_split CompleteTK r1 (realFringe l2t)
        (realFringe sp2 ++ realFringe tyt)
        (by simpa [List.append_assoc] using hR1)
    obtain ⟨pSp2, pTy, hpR2, hfrSp2, hfrTy⟩ :=
      map_eq_append_split CompleteTK r2 (realFringe sp2) (realFringe tyt) hR2
    obtain ⟨l2, rfl, hpSp2eq⟩ := leaf_of_head_tok hheadsp2 hfrSp2.symm
    have hpfx : pfx = [(.lparT, l0)] ++ pL2 ++ [(.rparT, l2)] ++ pTy := by
      rw [hp0, hp0eq, hpR1, hpR2, hpSp2eq]
      simp [List.append_assoc]
    have hfringeL2 : realFringe l2t = pL2.map CompleteTK := hfrL2.symm
    have hfringeTy : realFringe tyt = pTy.map CompleteTK := hfrTy.symm
    let parent : PT := mkNd (mkNT .nTbase)
      [.leaf (.tok .lparT, l0), l2t, .leaf (.tok .rparT, l2), tyt]
    have hfringeParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa using hfringe
    have hrelL2 : parsingRel l2t parent := by
      apply parsingRel_of_fringe_lt
      rw [← hfrL2, hfringeParent, hpfx]
      simp only [List.length_map, List.length_append, List.length_cons,
        List.length_nil]
      omega
    have hrelTy : parsingRel tyt parent := by
      apply parsingRel_of_fringe_lt
      rw [← hfrTy, hfringeParent, hpfx]
      simp only [List.length_map, List.length_append, List.length_cons,
        List.length_nil]
      omega
    let suffixL2 : List (Token × Locs) := (.rparT, l2) :: (pTy ++ sfx)
    have hstopL2 : suffixL2 ≠ [] →
        (holHd suffixL2).1 ∈ stoppers .nTypeList2 := by
      intro _
      simp [suffixL2, holHd, stoppers, firstSet_nTyOp]
    have hL2Raw := complete_child_auto parent l2t ih hrelL2 .nTypeList2
      (by complete_dom) pL2 suffixL2 hvalidL2 (by simpa using hheadl2)
      hstopL2 hfringeL2
    obtain ⟨eoL2, hL2Raw⟩ := hL2Raw
    have hL2Eval : PegEval cmlPEG (pL2 ++ suffixL2, pnt .nTypeList2)
        (.success suffixL2 [l2t] eoL2) := by
      simpa [pnt] using hL2Raw
    have hTyRaw := complete_child_auto parent tyt ih hrelTy .nTyOp
      (by complete_dom) pTy sfx hvalidTy (by simpa using hheadty)
      (fun _ => by simp [stoppers]) hfringeTy
    obtain ⟨eoTy, hTyRaw⟩ := hTyRaw
    have hTyEval : PegEval cmlPEG (pTy ++ sfx, pnt .nTyOp)
        (.success sfx [tyt] eoTy) := by
      simpa [pnt] using hTyRaw
    have hTokLpar : PegEval cmlPEG
        (((.lparT, l0) :: (pL2 ++ suffixL2)), tokeq .lparT)
        (.success (pL2 ++ suffixL2) (mktokLf (.lparT, l0)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l0 (pL2 ++ suffixL2)
    have hTokRpar : PegEval cmlPEG (suffixL2, tokeq .rparT)
        (.success (pTy ++ sfx) (mktokLf (.rparT, l2)) none) := by
      dsimp [suffixL2]
      exact pegEval_tokeq_self cmlPEG .rparT l2 (pTy ++ sfx)
    have hinput : pfx ++ sfx =
        (.lparT, l0) :: (pL2 ++ suffixL2) := by
      rw [hpfx]
      dsimp [suffixL2]
      simp [List.append_assoc]
    have hAlt2 : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.success sfx [mkNd (mkNT .nTbase)
          [.leaf (.tok .lparT, l0), l2t,
            .leaf (.tok .rparT, l2), tyt]] none) := by
      dsimp [alt2, nTbaseAlt2]
      have hTySeq := peg_seql_single_success cmlPEG (pnt .nTyOp) id hTyEval
      have hRparSeq := peg_seql_cons_success cmlPEG (tokeq .rparT)
        [pnt .nTyOp] id hTokRpar hTySeq
      have hL2Seq := peg_seql_cons_success cmlPEG (pnt .nTypeList2)
        [tokeq .rparT, pnt .nTyOp] id hL2Eval hRparSeq
      have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
        [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp] (bindNT .nTbase)
        hTokLpar hL2Seq
      rw [hinput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, suffixL2, List.append_assoc]
        using hAll
    obtain ⟨subsL2, hl2Eq⟩ := treeHead_nt_mkNode l2t .nTypeList2 pL2
      ⟨by simpa using hheadl2, hvalidL2,
        by simpa [CompleteTK] using hfringeL2⟩
    rw [hl2Eq] at hvalidL2
    rw [hl2Eq] at hfringeL2
    obtain ⟨hprodL2F, hchildrenL2, hfrflatL2⟩ :=
      complete_node_parts hvalidL2 hfringeL2 cmlG_fapply_TypeList2
    have hprodL2 : subsL2.map treeHead =
        [.nt (mkNT .nType), .tok .commaT, .nt (mkNT .nTypeList1)] := by
      simpa using hprodL2F
    obtain ⟨typeT, ls1, rfl, hheadType, hmapL1⟩ := children_cons hprodL2
    obtain ⟨spComma, ls2, rfl, hheadComma, hmapL2⟩ := children_cons hmapL1
    obtain ⟨tl1T, ls3, rfl, hheadTl1, hmapL3⟩ := children_cons hmapL2
    have hls3 : ls3 = [] := children_nil hmapL3
    subst hls3
    have hvalidType : validLptree cmlG typeT := hchildrenL2 typeT (by simp)
    have hfrL2Eq : realFringe typeT ++ realFringe spComma ++
        realFringe tl1T = pL2.map CompleteTK := by
      simpa [List.append_assoc] using hfrflatL2
    obtain ⟨pType, restT, hpType, hfrType, hrestT⟩ :=
      map_eq_append_split CompleteTK pL2 (realFringe typeT)
        (realFringe spComma ++ realFringe tl1T)
        (by simpa [List.append_assoc] using hfrL2Eq.symm)
    obtain ⟨pComma, pTl1, hpRestT, hfrCommaLeaf, hfrTl1⟩ :=
      map_eq_append_split CompleteTK restT (realFringe spComma)
        (realFringe tl1T) hrestT
    obtain ⟨lc, rfl, hpCommaEq⟩ := leaf_of_head_tok hheadComma hfrCommaLeaf.symm
    have hL2eq : pL2 = pType ++ ((.commaT, lc) :: pTl1) := by
      rw [hpType, hpRestT, hpCommaEq]
      simp
    let suffixType : List (Token × Locs) :=
      (.commaT, lc) :: (pTl1 ++ suffixL2)
    have hrelTypeT : parsingRel typeT parent := by
      apply parsingRel_of_fringe_lt
      rw [← hfrType, hfringeParent, hpfx, hpType, hpRestT, hpCommaEq]
      simp only [List.length_map, List.length_append, List.length_cons,
        List.length_nil]
      omega
    have hstopTypeT : suffixType ≠ [] →
        (holHd suffixType).1 ∈ stoppers .nType := by
      intro _
      simpa [suffixType, holHd] using comma_mem_stoppers_nType
    have hTypeRaw := complete_child_auto parent typeT ih hrelTypeT .nType
      (by complete_dom) pType suffixType hvalidType
      (by simpa using hheadType) hstopTypeT hfrType.symm
    obtain ⟨eoType, hTypeRaw⟩ := hTypeRaw
    have hTypeFail : PegEval cmlPEG
        (((.lparT, l0) :: (pType ++ suffixType)),
          seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT]
            (bindNT .nTbase))
        (.failure lc cmlPEG.tokFalse) := by
      apply nTbaseAlt1_fail_of_type (l0 := l0)
        (i1 := pType ++ suffixType) (cl := lc)
        (iComma := pTl1 ++ suffixL2) (rhT := [typeT]) (eoT := eoType)
      simpa [suffixType] using hTypeRaw
    have hInputType : pfx ++ sfx =
        (.lparT, l0) :: (pType ++ suffixType) := by
      rw [hinput, hL2eq]
      dsimp [suffixType]
      simp [List.append_assoc]
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure lc cmlPEG.tokFalse) := by
      dsimp [alt1, nTbaseAlt1]
      rw [hInputType]
      exact hTypeFail
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3, alt4] (by
        intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact ⟨lc, cmlPEG.tokFalse, hAlt1Fail⟩) hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append, List.nil_append] using hChoice
  · obtain ⟨sp0, xs1, rfl, hheadsp0, hmap1⟩ := children_cons hprod
    obtain ⟨x, xs2, rfl, hheadx, hmap2⟩ := children_cons hmap1
    obtain ⟨sp2, zs, rfl, hheadsp2, hmapzs⟩ := children_cons hmap2
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfrEq : realFringe sp0 ++ realFringe x ++ realFringe sp2 =
        pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨p0, rest1, hp0, hfrsp0, hrest1⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp0)
        (realFringe x ++ realFringe sp2)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨l0, rfl, hp0eq⟩ := leaf_of_head_tok hheadsp0 hfrsp0.symm
    obtain ⟨pX, pSp2, hpRest1, hfrx, hfrsp2⟩ :=
      map_eq_append_split CompleteTK rest1 (realFringe x) (realFringe sp2)
        (by simpa [List.append_assoc] using hrest1)
    obtain ⟨l2, rfl, hpSp2eq⟩ := leaf_of_head_tok hheadsp2 hfrsp2.symm
    have hpfx : pfx = (.lparT, l0) :: (pX ++ [(.rparT, l2)]) := by
      rw [hp0, hp0eq, hpRest1, hpSp2eq]
      simp
    let parent : PT := mkNd (mkNT .nTbase)
      [.leaf (.tok .lparT, l0), x, .leaf (.tok .rparT, l2)]
    have hfringeParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa [realFringe_mkNd, List.append_assoc] using hfrEq
    have hrelx : parsingRel x parent := by
      apply parsingRel_of_fringe_lt
      rw [hfringeParent, hpfx, ← hfrx]
      simp only [List.length_map, List.length_cons, List.length_append,
        List.length_nil]
      omega
    let r1 : List (Token × Locs) := (.rparT, l2) :: sfx
    have hstopX : r1 ≠ [] → (holHd r1).1 ∈ stoppers .nType := by
      intro _
      simp [r1, holHd, stoppers, firstSet_nTyOp]
    have hxRaw := complete_child_auto parent x ih hrelx .nType
      (by complete_dom) pX r1 hvalidx (by simpa using hheadx)
      hstopX hfrx.symm
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (pX ++ r1, pnt .nType)
        (.success r1 [x] eoX) := by
      simpa [pnt] using hxRaw
    have hTok1 : PegEval cmlPEG
        (((.lparT, l0) :: (pX ++ r1)), tokeq .lparT)
        (.success (pX ++ r1) (mktokLf (.lparT, l0)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l0 (pX ++ r1)
    have hTok2 : PegEval cmlPEG (((.rparT, l2) :: sfx), tokeq .rparT)
        (.success sfx (mktokLf (.rparT, l2)) none) :=
      pegEval_tokeq_self cmlPEG .rparT l2 sfx
    have hTok2Seq := peg_seql_single_success cmlPEG (tokeq .rparT) id hTok2
    have hXSeq := peg_seql_cons_success cmlPEG (pnt .nType)
      [tokeq .rparT] id hxEval hTok2Seq
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [pnt .nType, tokeq .rparT] (bindNT .nTbase) hTok1 hXSeq
    have hInput : pfx ++ sfx = (.lparT, l0) :: (pX ++ r1) := by
      rw [hpfx]
      dsimp [r1]
      simp
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nTbase)
          [.leaf (.tok .lparT, l0), x, .leaf (.tok .rparT, l2)]] none) := by
      dsimp [alt1, nTbaseAlt1]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, r1, List.append_assoc] using hAll
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2, alt3, alt4]
      hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice

private theorem equalsT_mem_stoppers_nOptionalSignatureAscription :
    (.equalsT : Token) ∈ stoppers .nOptionalSignatureAscription := by
  simp [stoppers]

private theorem endT_mem_stoppers_nDecls :
    (.endT : Token) ∈ stoppers .nDecls := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

theorem complete_nStructure (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nStructure) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nStructure) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nStructure)
    (hfringe : realFringe (mkNd (mkNT .nStructure) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nStructure) id)
      (.success sfx [mkNd (mkNT .nStructure) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Structure
  have hprod : subs.map treeHead =
      [.tok .structureT, .nt (mkNT .nStructName),
        .nt (mkNT .nOptionalSignatureAscription), .tok .equalsT,
        .tok .structT, .nt (mkNT .nDecls), .tok .endT] := by
    simpa using hprodF
  obtain ⟨spStruct, xs1, rfl, hheadSpStruct, hmap1⟩ := children_cons hprod
  obtain ⟨nameT, xs2, rfl, hheadName, hmap2⟩ := children_cons hmap1
  obtain ⟨optT, xs3, rfl, hheadOpt, hmap3⟩ := children_cons hmap2
  obtain ⟨spEq, xs4, rfl, hheadSpEq, hmap4⟩ := children_cons hmap3
  obtain ⟨spSkw, xs5, rfl, hheadSpSkw, hmap5⟩ := children_cons hmap4
  obtain ⟨declsT, xs6, rfl, hheadDecls, hmap6⟩ := children_cons hmap5
  obtain ⟨spEnd, zs, rfl, hheadSpEnd, hmapzs⟩ := children_cons hmap6
  have hzs : zs = [] := children_nil hmapzs
  subst hzs
  have hvalidName : validLptree cmlG nameT := hchildren nameT (by simp)
  have hvalidOpt : validLptree cmlG optT := hchildren optT (by simp)
  have hvalidDecls : validLptree cmlG declsT := hchildren declsT (by simp)
  have hfrEq : realFringe spStruct ++ realFringe nameT ++ realFringe optT ++
      realFringe spEq ++ realFringe spSkw ++ realFringe declsT ++
      realFringe spEnd = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfrflat
  obtain ⟨pStruct, r1, hpStruct, hfrStruct, hR1⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe spStruct)
      (realFringe nameT ++ realFringe optT ++ realFringe spEq ++
        realFringe spSkw ++ realFringe declsT ++ realFringe spEnd)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨lStruct, rfl, hpStructEq⟩ :=
    leaf_of_head_tok hheadSpStruct hfrStruct.symm
  obtain ⟨pName, r2, hpName, hfrName, hR2⟩ :=
    map_eq_append_split CompleteTK r1 (realFringe nameT)
      (realFringe optT ++ realFringe spEq ++ realFringe spSkw ++
        realFringe declsT ++ realFringe spEnd)
      (by simpa [List.append_assoc] using hR1)
  obtain ⟨pOpt, r3, hpOpt, hfrOpt, hR3⟩ :=
    map_eq_append_split CompleteTK r2 (realFringe optT)
      (realFringe spEq ++ realFringe spSkw ++ realFringe declsT ++
        realFringe spEnd)
      (by simpa [List.append_assoc] using hR2)
  obtain ⟨pEq, r4, hpEq, hfrEqLeaf, hR4⟩ :=
    map_eq_append_split CompleteTK r3 (realFringe spEq)
      (realFringe spSkw ++ realFringe declsT ++ realFringe spEnd)
      (by simpa [List.append_assoc] using hR3)
  obtain ⟨lEq, rfl, hpEqEq⟩ := leaf_of_head_tok hheadSpEq hfrEqLeaf.symm
  obtain ⟨pSkw, r5, hpSkw, hfrSkw, hR5⟩ :=
    map_eq_append_split CompleteTK r4 (realFringe spSkw)
      (realFringe declsT ++ realFringe spEnd)
      (by simpa [List.append_assoc] using hR4)
  obtain ⟨lSkw, rfl, hpSkwEq⟩ := leaf_of_head_tok hheadSpSkw hfrSkw.symm
  obtain ⟨pDecls, r6, hpDecls, hfrDecls, hfrEnd⟩ :=
    map_eq_append_split CompleteTK r5 (realFringe declsT)
      (realFringe spEnd) (by simpa [List.append_assoc] using hR5)
  obtain ⟨lEnd, rfl, hpEndEq⟩ := leaf_of_head_tok hheadSpEnd hfrEnd.symm
  let tDecls : List (Token × Locs) := [(.endT, lEnd)]
  let tStruct : List (Token × Locs) := pDecls ++ tDecls
  let tEq : List (Token × Locs) := (.structT, lSkw) :: tStruct
  let tOpt : List (Token × Locs) := (.equalsT, lEq) :: tEq
  let tName : List (Token × Locs) := pOpt ++ tOpt
  have hpfx : pfx = (.structureT, lStruct) ::
      (pName ++ (pOpt ++ ((.equalsT, lEq) ::
        ((.structT, lSkw) :: (pDecls ++ [(.endT, lEnd)]))))) := by
    rw [hpStruct, hpStructEq, hpName, hpOpt, hpEq, hpEqEq, hpSkw,
      hpSkwEq, hpDecls, hpEndEq]
    simp
  have hinput : pfx ++ sfx =
      (.structureT, lStruct) :: (pName ++ (tName ++ sfx)) := by
    rw [hpfx]
    dsimp [tName, tOpt, tEq, tStruct, tDecls]
    simp [List.append_assoc]
  let parent : PT := mkNd (mkNT .nStructure)
    [.leaf (.tok .structureT, lStruct), nameT, optT,
      .leaf (.tok .equalsT, lEq), .leaf (.tok .structT, lSkw),
      declsT, .leaf (.tok .endT, lEnd)]
  have hfringeParent : realFringe parent = pfx.map CompleteTK := by
    dsimp [parent]
    simpa using hfringe
  have hrelName : parsingRel nameT parent := by
    apply parsingRel_of_fringe_lt
    rw [← hfrName, hfringeParent, hpfx]
    simp only [List.length_map, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hrelOpt : parsingRel optT parent := by
    apply parsingRel_of_fringe_lt
    rw [← hfrOpt, hfringeParent, hpfx]
    simp only [List.length_map, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hrelDecls : parsingRel declsT parent := by
    apply parsingRel_of_fringe_lt
    rw [← hfrDecls, hfringeParent, hpfx]
    simp only [List.length_map, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hNameRaw := complete_child_auto parent nameT ih hrelName .nStructName
    (by complete_dom) pName (tName ++ sfx) hvalidName
    (by simpa using hheadName) (fun _ => by simp [stoppers]) hfrName.symm
  obtain ⟨eoName, hNameRaw⟩ := hNameRaw
  have hNameEval : PegEval cmlPEG (pName ++ (tName ++ sfx),
      pnt .nStructName) (.success (tName ++ sfx) [nameT] eoName) := by
    simpa [pnt] using hNameRaw
  have hstopOpt : tOpt ++ sfx ≠ [] →
      (holHd (tOpt ++ sfx)).1 ∈ stoppers .nOptionalSignatureAscription := by
    intro _
    simpa [holHd, tOpt] using
      equalsT_mem_stoppers_nOptionalSignatureAscription
  have hOptRaw := complete_child_auto parent optT ih hrelOpt
    .nOptionalSignatureAscription (by complete_dom) pOpt (tOpt ++ sfx)
    hvalidOpt (by simpa using hheadOpt) hstopOpt hfrOpt.symm
  obtain ⟨eoOpt, hOptRaw⟩ := hOptRaw
  have hOptEval : PegEval cmlPEG (tName ++ sfx,
      pnt .nOptionalSignatureAscription) (.success (tOpt ++ sfx) [optT] eoOpt) := by
    simpa [pnt, tName, List.append_assoc] using hOptRaw
  have hstopDecls : tDecls ++ sfx ≠ [] →
      (holHd (tDecls ++ sfx)).1 ∈ stoppers .nDecls := by
    intro _
    simpa [holHd, tDecls] using endT_mem_stoppers_nDecls
  have hDeclsRaw := complete_child_auto parent declsT ih hrelDecls .nDecls
    (by complete_dom) pDecls (tDecls ++ sfx) hvalidDecls
    (by simpa using hheadDecls) hstopDecls hfrDecls.symm
  obtain ⟨eoDecls, hDeclsRaw⟩ := hDeclsRaw
  have hDeclsEval : PegEval cmlPEG (pDecls ++ (tDecls ++ sfx),
      pnt .nDecls) (.success (tDecls ++ sfx) [declsT] eoDecls) := by
    simpa [pnt] using hDeclsRaw
  have hDeclsEval' : PegEval cmlPEG (tStruct ++ sfx, pnt .nDecls)
      (.success (tDecls ++ sfx) [declsT] eoDecls) := by
    simpa [tStruct, List.append_assoc] using hDeclsEval
  have hTokEnd : PegEval cmlPEG (((.endT, lEnd) :: sfx), tokeq .endT)
      (.success sfx (mktokLf (.endT, lEnd)) none) :=
    pegEval_tokeq_self cmlPEG .endT lEnd sfx
  have hEndSeq := peg_seql_single_success cmlPEG (tokeq .endT) id hTokEnd
  have hDeclsSeq := peg_seql_cons_success cmlPEG (pnt .nDecls)
    [tokeq .endT] id hDeclsEval' hEndSeq
  have hTokSkw : PegEval cmlPEG
      (((.structT, lSkw) :: (tStruct ++ sfx)), tokeq .structT)
      (.success (tStruct ++ sfx) (mktokLf (.structT, lSkw)) none) :=
    pegEval_tokeq_self cmlPEG .structT lSkw (tStruct ++ sfx)
  have hSkwSeq := peg_seql_cons_success cmlPEG (tokeq .structT)
    [pnt .nDecls, tokeq .endT] id hTokSkw hDeclsSeq
  have hTokEq : PegEval cmlPEG
      (((.equalsT, lEq) :: (tEq ++ sfx)), tokeq .equalsT)
      (.success (tEq ++ sfx) (mktokLf (.equalsT, lEq)) none) :=
    pegEval_tokeq_self cmlPEG .equalsT lEq (tEq ++ sfx)
  have hEqSeq := peg_seql_cons_success cmlPEG (tokeq .equalsT)
    [tokeq .structT, pnt .nDecls, tokeq .endT] id hTokEq hSkwSeq
  have hOptSeq := peg_seql_cons_success cmlPEG
    (pnt .nOptionalSignatureAscription)
    [tokeq .equalsT, tokeq .structT, pnt .nDecls, tokeq .endT] id
    hOptEval hEqSeq
  have hNameSeq := peg_seql_cons_success cmlPEG (pnt .nStructName)
    [pnt .nOptionalSignatureAscription, tokeq .equalsT, tokeq .structT,
      pnt .nDecls, tokeq .endT] id hNameEval hOptSeq
  have hTokStructT : PegEval cmlPEG
      (((.structureT, lStruct) :: (pName ++ (tName ++ sfx))),
        tokeq .structureT)
      (.success (pName ++ (tName ++ sfx))
        (mktokLf (.structureT, lStruct)) none) :=
    pegEval_tokeq_self cmlPEG .structureT lStruct
      (pName ++ (tName ++ sfx))
  have hAll := peg_seql_cons_success cmlPEG (tokeq .structureT)
    [pnt .nStructName, pnt .nOptionalSignatureAscription, tokeq .equalsT,
      tokeq .structT, pnt .nDecls, tokeq .endT] (bindNT .nStructure)
    hTokStructT hNameSeq
  have hAll' : PegEval cmlPEG (pfx ++ sfx,
      seqlCml [tokeq .structureT, pnt .nStructName,
        pnt .nOptionalSignatureAscription, tokeq .equalsT, tokeq .structT,
        pnt .nDecls, tokeq .endT] (bindNT .nStructure))
      (.success sfx [mkNd (mkNT .nStructure)
        [.leaf (.tok .structureT, lStruct), nameT, optT,
          .leaf (.tok .equalsT, lEq), .leaf (.tok .structT, lSkw),
          declsT, .leaf (.tok .endT, lEnd)]] none) := by
    rw [hinput]
    simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
  have hruleF : holFapply cmlPEG.rules (mkNT .nStructure) =
      seqlCml [tokeq .structureT, pnt .nStructName,
        pnt .nOptionalSignatureAscription, tokeq .equalsT, tokeq .structT,
        pnt .nDecls, tokeq .endT] (bindNT .nStructure) :=
    holFapply_of_lookup cmlPEG_rules_nStructure
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  simpa using hAll'

end Flapjack.CakeParser
