module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.TypeMonoCore

@[expose] public section

/-! Completeness cases for mixed type-name and base-type choices of
`completeness` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nTypeName (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTypeName) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTypeName) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeName)
    (hfringe : realFringe (mkNd (mkNT .nTypeName) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTypeName) id)
      (.success sfx [mkNd (mkNT .nTypeName) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TypeName
  have hprod : subs.map treeHead = [.nt (mkNT .nUQTyOp)] ∨
      subs.map treeHead =
        [.tok .lparT, .nt (mkNT .nTyVarList), .tok .rparT,
          .nt (mkNT .nUQTyOp)] ∨
      (∃ m, subs.map treeHead =
        [.tok (.tyvarT m), .nt (mkNT .nUQTyOp)]) := by
    simpa using hprodF
  let alt1 : CmlRule := pegfCml (pnt .nUQTyOp) (bindNT .nTypeName)
  let alt2 : CmlRule := seqlCml [tokeq .lparT, pnt .nTyVarList,
    tokeq .rparT, pnt .nUQTyOp] (bindNT .nTypeName)
  let alt3 : CmlRule := seqlCml [.tok isTyvarT mktokLf, pnt .nUQTyOp]
    (bindNT .nTypeName)
  let alts : List CmlRule := [alt1, alt2, alt3]
  have hruleF : holFapply cmlPEG.rules (mkNT .nTypeName) =
      choicelCml alts := by
    simpa [alts, alt1, alt2, alt3] using
      holFapply_of_lookup cmlPEG_rules_nTypeName
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    have hrelx : parsingRel x (mkNd (mkNT .nTypeName) [x]) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringex, hfringe]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, ntRank]
    have hxRaw := complete_child_auto (mkNd (mkNT .nTypeName) [x])
      x ih hrelx .nUQTyOp (by complete_dom) pfx sfx hvalidx
      (by simpa using hheadx) (fun _ => by simp [stoppers]) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nTypeName) [x]] none) := by
      dsimp [alt1]
      rw [peg_pegf_success_iff]
      exact ⟨[x], eoX, by simpa [pnt] using hxRaw,
        by simp [bindNT, bindNT0, mkNd], rfl⟩
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2, alt3] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    exact hChoice
  rcases hprod with hprod | ⟨m, hprodT⟩
  · obtain ⟨sp1, xs, rfl, hheadsp1, hmap1⟩ := children_cons hprod
    obtain ⟨x, xs2, rfl, hheadx, hmap2⟩ := children_cons hmap1
    obtain ⟨sp2, xs3, rfl, hheadsp2, hmap3⟩ := children_cons hmap2
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap3
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe sp1 ++ realFringe x ++ realFringe sp2 ++
        realFringe y = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨p1, pRest, hp1, hfrsp1, hRest⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp1)
        (realFringe x ++ realFringe sp2 ++ realFringe y)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨l1, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp1 hfrsp1.symm
    obtain ⟨pX, pRest2, hpRest, hfrx, hRest2⟩ :=
      map_eq_append_split CompleteTK pRest (realFringe x)
        (realFringe sp2 ++ realFringe y)
        (by simpa [List.append_assoc] using hRest)
    obtain ⟨pTok2, pY, hptok, hfrsp2, hfry⟩ :=
      map_eq_append_split CompleteTK pRest2 (realFringe sp2) (realFringe y)
        hRest2
    obtain ⟨l2, rfl, hpTok2eq⟩ := leaf_of_head_tok hheadsp2 hfrsp2.symm
    have hpfx : pfx = (.lparT, l1) :: (pX ++ ((.rparT, l2) :: pY)) := by
      rw [hp1, hp1eq, hpRest, hptok, hpTok2eq]
      simp
    have hfrEq' : realFringe (.leaf (.tok .lparT, l1)) ++ realFringe x ++
        realFringe (.leaf (.tok .rparT, l2)) ++ realFringe y =
          pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrEq
    let parent : PT := mkNd (mkNT .nTypeName)
      [.leaf (.tok .lparT, l1), x, .leaf (.tok .rparT, l2), y]
    have hfrParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      rw [realFringe_mkNd]
      simpa [List.append_assoc] using hfrEq'
    have hrelx : parsingRel x parent := by
      apply parsingRel_of_fringe_lt
      rw [hfrParent, ← hfrEq']
      simp only [realFringe, List.length_append, List.length_cons,
        List.length_nil]
      omega
    have hrely : parsingRel y parent := by
      apply parsingRel_of_fringe_lt
      rw [hfrParent, ← hfrEq']
      simp only [realFringe, List.length_append, List.length_cons,
        List.length_nil]
      omega
    let r1 : List (Token × Locs) := (.rparT, l2) :: (pY ++ sfx)
    have hstopX : r1 ≠ [] →
        (holHd r1).1 ∈ stoppers .nTyVarList := by
      intro _
      simp [r1, holHd, stoppers]
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nUQTyOp := by
      intro _
      simp [stoppers]
    have hxRaw := complete_child_auto parent x ih hrelx .nTyVarList
      (by complete_dom) pX r1 hvalidx (by simpa using hheadx)
      hstopX hfrx.symm
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (pX ++ r1, pnt .nTyVarList)
        (.success r1 [x] eoX) := by
      simpa [pnt] using hxRaw
    have hyRaw := complete_child_auto parent y ih hrely .nUQTyOp
      (by complete_dom) pY sfx hvalidy (by simpa using hheady)
      hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nUQTyOp)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hTok1 : PegEval cmlPEG
        (((.lparT, l1) :: (pX ++ r1)), tokeq .lparT)
        (.success (pX ++ r1) (mktokLf (.lparT, l1)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l1 (pX ++ r1)
    have hTok2 : PegEval cmlPEG
        (((.rparT, l2) :: (pY ++ sfx)), tokeq .rparT)
        (.success (pY ++ sfx) (mktokLf (.rparT, l2)) none) :=
      pegEval_tokeq_self cmlPEG .rparT l2 (pY ++ sfx)
    have hYSeq := peg_seql_single_success cmlPEG (pnt .nUQTyOp) id hyEval
    have hTok2Seq := peg_seql_cons_success cmlPEG (tokeq .rparT)
      [pnt .nUQTyOp] id hTok2 hYSeq
    have hXSeq := peg_seql_cons_success cmlPEG (pnt .nTyVarList)
      [tokeq .rparT, pnt .nUQTyOp] id hxEval hTok2Seq
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [pnt .nTyVarList, tokeq .rparT, pnt .nUQTyOp] (bindNT .nTypeName)
      hTok1 hXSeq
    have hInput : pfx ++ sfx = (.lparT, l1) :: (pX ++ r1) := by
      rw [hpfx]
      dsimp [r1]
      simp [List.append_assoc]
    have hAlt2 : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.success sfx [mkNd (mkNT .nTypeName)
          [.leaf (.tok .lparT, l1), x, .leaf (.tok .rparT, l2), y]] none) := by
      dsimp [alt2]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, r1, List.append_assoc] using hAll
    have hnot : (.lparT : Token) ∉ firstSet cmlG [.nt (mkNT .nUQTyOp)] := by
      rw [firstSet_nUQTyOp []]
      simp
    obtain ⟨fl, fe, hfail1⟩ := pegf_pnt_fail_of_notin
      (N := .nUQTyOp) (f := bindNT .nTypeName) (tk := .lparT)
      (l := l1) (rest := pX ++ r1) hnot notPeg0_nUQTyOp mem_Gexprs_nUQTyOp
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1) (.failure fl fe) := by
      dsimp [alt1]
      rw [hInput]
      exact hfail1
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3] (by
        intro b hb
        simp at hb
        subst b
        exact ⟨fl, fe, hAlt1Fail⟩) hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprodT
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe sp ++ realFringe y = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨pTok, pY, hpTok, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe y)
        hfrEq.symm
    obtain ⟨l, rfl, hpTokeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    have hpfx : pfx = (.tyvarT m, l) :: pY := by
      rw [hpTok, hpTokeq]
      rfl
    have hfrParent : realFringe (mkNd (mkNT .nTypeName)
        [.leaf (.tok (.tyvarT m), l), y]) =
        realFringe (.leaf (.tok (.tyvarT m), l) : PT) ++ realFringe y := by
      rw [realFringe_mkNd]
      simp [realFringe]
    have hrely : parsingRel y (mkNd (mkNT .nTypeName)
        [.leaf (.tok (.tyvarT m), l), y]) := by
      apply parsingRel_of_extra_left hfrParent
      intro hnil
      simp [realFringe] at hnil
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nUQTyOp := by
      intro _
      simp [stoppers]
    have hyRaw := complete_child_auto
      (mkNd (mkNT .nTypeName) [.leaf (.tok (.tyvarT m), l), y])
      y ih hrely .nUQTyOp (by complete_dom) pY sfx hvalidy
      (by simpa using hheady) hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nUQTyOp)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hP : isTyvarT (.tyvarT m) = true := by simp [isTyvarT]
    have hTok : PegEval cmlPEG
        (((.tyvarT m, l) :: (pY ++ sfx)), .tok isTyvarT mktokLf)
        (.success (pY ++ sfx) (mktokLf (.tyvarT m, l)) none) :=
      (peg_eval_tok_SOME cmlPEG (((.tyvarT m, l) :: (pY ++ sfx)))
        isTyvarT mktokLf (pY ++ sfx) (mktokLf (.tyvarT m, l)) none).mpr
        ⟨.tyvarT m, l, hP, rfl, rfl, rfl⟩
    have hYSeq := peg_seql_single_success cmlPEG (pnt .nUQTyOp) id hyEval
    have hAll := peg_seql_cons_success cmlPEG (.tok isTyvarT mktokLf)
      [pnt .nUQTyOp] (bindNT .nTypeName) hTok hYSeq
    have hInput : pfx ++ sfx = (.tyvarT m, l) :: (pY ++ sfx) := by
      rw [hpfx]
      simp
    have hAlt3 : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.success sfx [mkNd (mkNT .nTypeName)
          [.leaf (.tok (.tyvarT m), l), y]] none) := by
      dsimp [alt3]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
    have hnot : (.tyvarT m : Token) ∉ firstSet cmlG [.nt (mkNT .nUQTyOp)] := by
      rw [firstSet_nUQTyOp []]
      simp
    obtain ⟨fl1, fe1, hfail1'⟩ := pegf_pnt_fail_of_notin
      (N := .nUQTyOp) (f := bindNT .nTypeName) (tk := .tyvarT m)
      (l := l) (rest := pY ++ sfx) hnot notPeg0_nUQTyOp mem_Gexprs_nUQTyOp
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure fl1 fe1) := by
      dsimp [alt1]
      rw [hInput]
      exact hfail1'
    have hne : (.tyvarT m : Token) ≠ .lparT := by simp
    have hfail2' : PegEval cmlPEG
        (((.tyvarT m, l) :: (pY ++ sfx)),
          seqlCml [tokeq .lparT, pnt .nTyVarList, tokeq .rparT,
            pnt .nUQTyOp] (bindNT .nTypeName))
        (.failure l cmlPEG.tokFalse) :=
      peg_seql_tok_fail_of_ne (t := .lparT) (tk := .tyvarT m)
        (l := l) (i := pY ++ sfx)
        [pnt .nTyVarList, tokeq .rparT, pnt .nUQTyOp]
        (bindNT .nTypeName) hne
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hInput]
      exact hfail2'
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨fl1, fe1, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩) hAlt3
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice

theorem complete_nPTbase (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPTbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPTbase) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPTbase)
    (hfringe : realFringe (mkNd (mkNT .nPTbase) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPTbase) id)
      (.success sfx [mkNd (mkNT .nPTbase) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PTbase
  have hprod :
      (∃ m, subs.map treeHead = [.tok (.tyvarT m)]) ∨
      subs.map treeHead = [.nt (mkNT .nTyOp)] ∨
      subs.map treeHead =
        [.tok .lparT, .nt (mkNT .nType), .tok .rparT] := by
    simpa using hprodF
  let alt1 : CmlRule := seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT]
    (bindNT .nPTbase)
  let alt2 : CmlRule := .tok isTyvarT
    (fun t => bindNT .nPTbase (mktokLf t))
  let alt3 : CmlRule := pegfCml (pnt .nTyOp) (bindNT .nPTbase)
  let alts : List CmlRule := [alt1, alt2, alt3]
  have hruleF : holFapply cmlPEG.rules (mkNT .nPTbase) =
      choicelCml alts := by
    simpa [alts, alt1, alt2, alt3] using
      holFapply_of_lookup cmlPEG_rules_nPTbase
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with ⟨m, hprod⟩ | hprod | hprod
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isTyvarT (.tyvarT m) = true := by simp [isTyvarT]
    have hAlt2 : PegEval cmlPEG (((.tyvarT m, l) :: sfx), alt2)
        (.success sfx [mkNd (mkNT .nPTbase)
          [.leaf (.tok (.tyvarT m), l)]] none) := by
      dsimp [alt2]
      simpa [mkNd] using eval_tok_bind_leaf .nPTbase isTyvarT
        (.tyvarT m) l sfx hP
    have hne : (.tyvarT m : Token) ≠ .lparT := by simp
    have hAlt1Fail : PegEval cmlPEG (((.tyvarT m, l) :: sfx), alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := .tyvarT m)
        (l := l) (i := sfx) [pnt .nType, tokeq .rparT]
        (bindNT .nPTbase) hne
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3] (by
        intro b hb
        simp at hb
        subst b
        exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩) hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfrflat
    have hrelx : parsingRel x (mkNd (mkNT .nPTbase) [x]) := by
      apply parsingRel_of_fringe_eq
      · rw [hfringex, hfringe]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, ntRank]
    have hxRaw := complete_child_auto (mkNd (mkNT .nPTbase) [x])
      x ih hrelx .nTyOp (by complete_dom) pfx sfx hvalidx
      (by simpa using hheadx) (fun _ => by simp [stoppers]) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hAlt3 : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.success sfx [mkNd (mkNT .nPTbase) [x]] none) := by
      dsimp [alt3]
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
      have hne : tk ≠ .lparT := hneLpar
      have hAlt1Fail : PegEval cmlPEG (((tk, l) :: tl) ++ sfx, alt1)
          (.failure l cmlPEG.tokFalse) := by
        dsimp [alt1]
        exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := tk)
          (l := l) (i := tl ++ sfx) [pnt .nType, tokeq .rparT]
          (bindNT .nPTbase) hne
      obtain ⟨fl2, fe2, hfail2⟩ := tok_bind_fail_pred .nPTbase isTyvarT
        (tk := tk) (l := l) (rest := tl ++ sfx) hnotTyvar
      have hAlt2Fail : PegEval cmlPEG (((tk, l) :: tl) ++ sfx, alt2)
          (.failure fl2 fe2) := by
        dsimp [alt2]
        exact hfail2
      obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
        [alt1, alt2] alt3 [] (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
          · exact ⟨fl2, fe2, hAlt2Fail⟩) hAlt3
      refine ⟨eo, ?_⟩
      apply peg_nt_of_rule hlook
      simpa [alts] using hChoice
  · obtain ⟨sp1, xs, rfl, hheadsp1, hmap1⟩ := children_cons hprod
    obtain ⟨x, xs2, rfl, hheadx, hmap2⟩ := children_cons hmap1
    obtain ⟨sp2, zs, rfl, hheadsp2, hmapzs⟩ := children_cons hmap2
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfrEq : realFringe sp1 ++ realFringe x ++ realFringe sp2 =
        pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨p1, pRest, hp1, hfrsp1, hRest⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp1)
        (realFringe x ++ realFringe sp2)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨l1, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp1 hfrsp1.symm
    obtain ⟨pX, p2, hpRest, hfrx, hfrsp2⟩ :=
      map_eq_append_split CompleteTK pRest (realFringe x) (realFringe sp2)
        (by simpa [List.append_assoc] using hRest)
    obtain ⟨l2, rfl, hp2eq⟩ := leaf_of_head_tok hheadsp2 hfrsp2.symm
    have hpfx : pfx = (.lparT, l1) :: (pX ++ [(.rparT, l2)]) := by
      rw [hp1, hp1eq, hpRest, hp2eq]
      simp
    let parent : PT := mkNd (mkNT .nPTbase)
      [.leaf (.tok .lparT, l1), x, .leaf (.tok .rparT, l2)]
    have hfrParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa [realFringe_mkNd, List.append_assoc] using hfrEq
    have hrelx : parsingRel x parent := by
      apply parsingRel_of_fringe_lt
      rw [hfrParent, hpfx, ← hfrx]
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
        (((.lparT, l1) :: (pX ++ r1)), tokeq .lparT)
        (.success (pX ++ r1) (mktokLf (.lparT, l1)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l1 (pX ++ r1)
    have hTok2 : PegEval cmlPEG (((.rparT, l2) :: sfx), tokeq .rparT)
        (.success sfx (mktokLf (.rparT, l2)) none) :=
      pegEval_tokeq_self cmlPEG .rparT l2 sfx
    have hTok2Seq := peg_seql_single_success cmlPEG (tokeq .rparT) id hTok2
    have hXSeq := peg_seql_cons_success cmlPEG (pnt .nType)
      [tokeq .rparT] id hxEval hTok2Seq
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [pnt .nType, tokeq .rparT] (bindNT .nPTbase) hTok1 hXSeq
    have hInput : pfx ++ sfx = (.lparT, l1) :: (pX ++ r1) := by
      rw [hpfx]
      dsimp [r1]
      simp
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nPTbase)
          [.leaf (.tok .lparT, l1), x, .leaf (.tok .rparT, l2)]] none) := by
      dsimp [alt1]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, r1, List.append_assoc] using hAll
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2, alt3] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice

end Flapjack.CakeParser
