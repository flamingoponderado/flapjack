module

public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes
public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes

@[expose] public section

/-! Additional fixed-shape completeness cases of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nFDecl (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nFDecl) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nFDecl) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nFDecl)
    (hfringe : realFringe (mkNd (mkNT .nFDecl) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nFDecl) id)
      (.success sfx [mkNd (mkNT .nFDecl) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_FDecl
  have hprod : subs.map treeHead =
      [.nt (mkNT .nV), .nt (mkNT .nPbaseList1), .tok .equalsT,
        .nt (mkNT .nE)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nFDecl) =
      seqlCml [pnt .nV, pnt .nPbaseList1, tokeq .equalsT, pnt .nE]
        (bindNT .nFDecl) :=
    holFapply_of_lookup cmlPEG_rules_nFDecl
  refine complete_nt_nt_tok_nt_case (N := .nFDecl) (N1 := .nV)
    (N2 := .nPbaseList1) (N3 := .nE) (tok := .equalsT)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdom1 := by complete_dom) (hdom2 := by complete_dom)
    (hdom3 := by complete_dom)
    (hN1stop := by simp [stoppers])
    (hstopTok := by
      simp [stoppers, firstSet_nPbase, firstSet_nConstructorName,
        firstSet_nV])
    (hsubN3 := subset_rfl)
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nDconstructor (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nDconstructor) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nDconstructor) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDconstructor)
    (hfringe : realFringe (mkNd (mkNT .nDconstructor) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDconstructor) id)
      (.success sfx [mkNd (mkNT .nDconstructor) subs] eo) := by
  obtain ⟨hprodF, -, -⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Dconstructor
  have hprod : subs.map treeHead =
      [.nt (mkNT .nUQConstructorName), .nt (mkNT .nTbaseList)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nDconstructor) =
      seqlCml [pnt .nUQConstructorName, pnt .nTbaseList]
        (bindNT .nDconstructor) :=
    holFapply_of_lookup cmlPEG_rules_nDconstructor
  exact complete_nt_nt_case (N := .nDconstructor)
    (N1 := .nUQConstructorName) (N2 := .nTbaseList)
    (hdom := by complete_dom) (hruleF := hruleF)
    (hdom1 := by complete_dom) (hdom2 := by complete_dom)
    (hHeadStop := by simp [stoppers])
    (hsubN2 := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto)
    (hnotNullHead := not_nullable_UQConstructorName)
    (hrankHead := by simp [ntRank])
    subs ih hvalid pfx sfx hstop hfringe hprod

theorem complete_nPEsfx (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPEsfx) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPEsfx) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPEsfx)
    (hfringe : realFringe (mkNd (mkNT .nPEsfx) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPEsfx) id)
      (.success sfx [mkNd (mkNT .nPEsfx) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PEsfx
  have hprod : subs.map treeHead = [] ∨
      subs.map treeHead =
        [.tok .handleT, .nt (mkNT .nPEs)] ∨
      subs.map treeHead =
        [.tok .barT, .nt (mkNT .nPEs)] := by
    simpa using hprodF
  let alt1 : CmlRule := seqlCml [tokeq .handleT, pnt .nPEs]
    (bindNT .nPEsfx)
  let alt2 : CmlRule := seqlCml [tokeq .barT, pnt .nPEs]
    (bindNT .nPEsfx)
  let alt3 : CmlRule := pegfCml (.empty []) (bindNT .nPEsfx)
  let alts : List CmlRule := [alt1, alt2, alt3]
  have hruleF : holFapply cmlPEG.rules (mkNT .nPEsfx) =
      choicelCml alts := by
    simpa [alts, alt1, alt2, alt3] using
      holFapply_of_lookup cmlPEG_rules_nPEsfx
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  have hsubPEs : stoppers .nPEsfx ⊆ stoppers .nPEs := by
    intro t ht
    simpa [stoppers] using ht
  rcases hprod with hprod | hprod | hprod
  · have hsubs : subs = [] := by
      simpa using List.map_eq_nil_iff.mp hprod
    subst hsubs
    have hpfx : pfx = [] := by
      have hmap : pfx.map CompleteTK = [] := by
        simpa [realFringe_mkNd] using hfringe.symm
      exact List.map_eq_nil_iff.mp hmap
    have htHandle : (.handleT : Token) ∉ stoppers .nPEsfx := by
      simp [stoppers, nestoppers]
    have htBar : (.barT : Token) ∉ stoppers .nPEsfx := by
      simp [stoppers, nestoppers]
    obtain ⟨fl1, fe1, htok1⟩ := peg_tokeq_fail_of_stopper (N := .nPEsfx)
      (i := []) (sfx := sfx) (fun h => (h rfl).elim)
      (fun hh => hstop hh.2) htHandle
    have hfail1 : PegEval cmlPEG (sfx, alt1) (.failure fl1 fe1) := by
      dsimp [alt1]
      exact peg_seql_cons_failure_of_head cmlPEG (tokeq .handleT)
        [pnt .nPEs] (bindNT .nPEsfx) (by simpa using htok1)
    obtain ⟨fl2, fe2, htok2⟩ := peg_tokeq_fail_of_stopper (N := .nPEsfx)
      (i := []) (sfx := sfx) (fun h => (h rfl).elim)
      (fun hh => hstop hh.2) htBar
    have hfail2 : PegEval cmlPEG (sfx, alt2) (.failure fl2 fe2) := by
      dsimp [alt2]
      exact peg_seql_cons_failure_of_head cmlPEG (tokeq .barT)
        [pnt .nPEs] (bindNT .nPEsfx) (by simpa using htok2)
    have hAlt3 : PegEval cmlPEG (sfx, alt3)
        (.success sfx [mkNd (mkNT .nPEsfx) []] none) := by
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
        · exact ⟨fl1, fe1, hfail1⟩
        · exact ⟨fl2, fe2, hfail2⟩) hAlt3
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hpfx, List.nil_append]
    simpa [alts] using hChoice
  · obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe sp ++ realFringe y = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨pTok, pY, hpTok, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe y)
        hfrEq.symm
    obtain ⟨l, rfl, hpTokeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    have hpfx : pfx = (.handleT, l) :: pY := by
      rw [hpTok, hpTokeq]
      rfl
    have hfrParent : realFringe (mkNd (mkNT .nPEsfx)
        [.leaf (.tok .handleT, l), y]) =
        realFringe (.leaf (.tok .handleT, l) : PT) ++ realFringe y := by
      rw [realFringe_mkNd]
      simp [realFringe]
    have hrely : parsingRel y (mkNd (mkNT .nPEsfx)
        [.leaf (.tok .handleT, l), y]) := by
      apply parsingRel_of_extra_left hfrParent
      intro hnil
      simp [realFringe] at hnil
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPEs :=
      fun hne => hsubPEs (hstop hne)
    have hyRaw := complete_child_auto
      (mkNd (mkNT .nPEsfx) [.leaf (.tok .handleT, l), y])
      y ih hrely .nPEs (by complete_dom) pY sfx hvalidy
      (by simpa using hheady) hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nPEs)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hTok : PegEval cmlPEG (((.handleT, l) :: (pY ++ sfx)),
        tokeq .handleT)
        (.success (pY ++ sfx) (mktokLf (.handleT, l)) none) :=
      pegEval_tokeq_self cmlPEG .handleT l (pY ++ sfx)
    have hYSeq := peg_seql_single_success cmlPEG (pnt .nPEs) id hyEval
    have hAll := peg_seql_cons_success cmlPEG (tokeq .handleT)
      [pnt .nPEs] (bindNT .nPEsfx) hTok hYSeq
    have hInput : pfx ++ sfx = (.handleT, l) :: (pY ++ sfx) := by
      rw [hpfx]
      simp
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nPEsfx)
          [.leaf (.tok .handleT, l), y]] none) := by
      dsimp [alt1]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2, alt3] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe sp ++ realFringe y = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨pTok, pY, hpTok, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe y)
        hfrEq.symm
    obtain ⟨l, rfl, hpTokeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    have hpfx : pfx = (.barT, l) :: pY := by
      rw [hpTok, hpTokeq]
      rfl
    have hfrParent : realFringe (mkNd (mkNT .nPEsfx)
        [.leaf (.tok .barT, l), y]) =
        realFringe (.leaf (.tok .barT, l) : PT) ++ realFringe y := by
      rw [realFringe_mkNd]
      simp [realFringe]
    have hrely : parsingRel y (mkNd (mkNT .nPEsfx)
        [.leaf (.tok .barT, l), y]) := by
      apply parsingRel_of_extra_left hfrParent
      intro hnil
      simp [realFringe] at hnil
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPEs :=
      fun hne => hsubPEs (hstop hne)
    have hyRaw := complete_child_auto
      (mkNd (mkNT .nPEsfx) [.leaf (.tok .barT, l), y])
      y ih hrely .nPEs (by complete_dom) pY sfx hvalidy
      (by simpa using hheady) hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nPEs)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hTok : PegEval cmlPEG (((.barT, l) :: (pY ++ sfx)),
        tokeq .barT)
        (.success (pY ++ sfx) (mktokLf (.barT, l)) none) :=
      pegEval_tokeq_self cmlPEG .barT l (pY ++ sfx)
    have hYSeq := peg_seql_single_success cmlPEG (pnt .nPEs) id hyEval
    have hAll := peg_seql_cons_success cmlPEG (tokeq .barT)
      [pnt .nPEs] (bindNT .nPEsfx) hTok hYSeq
    have hInput : pfx ++ sfx = (.barT, l) :: (pY ++ sfx) := by
      rw [hpfx]
      simp
    have hAlt2 : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.success sfx [mkNd (mkNT .nPEsfx)
          [.leaf (.tok .barT, l), y]] none) := by
      dsimp [alt2]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
    have hne : (.barT : Token) ≠ .handleT := by simp
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hInput]
      exact peg_seql_tok_fail_of_ne (t := .handleT) (tk := .barT)
        (l := l) (i := pY ++ sfx) [pnt .nPEs] (bindNT .nPEsfx) hne
    obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3] (by
        intro b hb
        simp at hb
        subst b
        exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩) hAlt2
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice

private theorem rpar_notin_firstSet_nPatternList :
    (.rparT : Token) ∉ firstSet cmlG [Symbol.nt (mkNT .nPatternList)] := by
  simp [firstSet_nPatternList, firstSet_nPattern, firstSet_nPbase,
    firstSet_nV, firstSet_nConstructorName]

private theorem rpar_mem_stoppers_nPatternList :
    (.rparT : Token) ∈ stoppers .nPatternList := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName,
    Flapjack.CakeParser.Grammar.validPrefixSym]

theorem complete_nPtuple (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPtuple) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPtuple) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPtuple)
    (hfringe : realFringe (mkNd (mkNT .nPtuple) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPtuple) id)
      (.success sfx [mkNd (mkNT .nPtuple) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Ptuple
  have hprod : subs.map treeHead = [.tok .lparT, .tok .rparT] ∨
      subs.map treeHead =
        [.tok .lparT, .nt (mkNT .nPatternList), .tok .rparT] := by
    simpa using hprodF
  let alt1 : CmlRule := seqlCml [tokeq .lparT, tokeq .rparT]
    (bindNT .nPtuple)
  let alt2 : CmlRule := seqlCml [tokeq .lparT, pnt .nPatternList,
    tokeq .rparT] (bindNT .nPtuple)
  let alts : List CmlRule := [alt1, alt2]
  have hruleF : holFapply cmlPEG.rules (mkNT .nPtuple) =
      choicelCml alts := by
    simpa [alts, alt1, alt2, nPtupleRule_unfold] using
      holFapply_of_lookup cmlPEG_rules_nPtuple
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod
  · obtain ⟨sp1, xs, rfl, hheadsp1, hmap1⟩ := children_cons hprod
    obtain ⟨sp2, zs, rfl, hheadsp2, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hfrEq : realFringe sp1 ++ realFringe sp2 = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨p1, p2, hp1, hfr1, hfr2⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp1) (realFringe sp2)
        hfrEq.symm
    obtain ⟨l1, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp1 hfr1.symm
    obtain ⟨l2, rfl, hp2eq⟩ := leaf_of_head_tok hheadsp2 hfr2.symm
    have hpfx : pfx = [(.lparT, l1), (.rparT, l2)] := by
      rw [hp1, hp1eq, hp2eq]
      rfl
    have hTok1 : PegEval cmlPEG
        (((.lparT, l1) :: ((.rparT, l2) :: sfx)), tokeq .lparT)
        (.success (((.rparT, l2) :: sfx)) (mktokLf (.lparT, l1)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l1 ((.rparT, l2) :: sfx)
    have hTok2 : PegEval cmlPEG
        (((.rparT, l2) :: sfx), tokeq .rparT)
        (.success sfx (mktokLf (.rparT, l2)) none) :=
      pegEval_tokeq_self cmlPEG .rparT l2 sfx
    have hTok2Seq := peg_seql_single_success cmlPEG (tokeq .rparT) id hTok2
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [tokeq .rparT] (bindNT .nPtuple) hTok1 hTok2Seq
    have hInput : pfx ++ sfx =
        (.lparT, l1) :: ((.rparT, l2) :: sfx) := by
      rw [hpfx]
      simp
    have hAlt1 : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.success sfx [mkNd (mkNT .nPtuple)
          [.leaf (.tok .lparT, l1), .leaf (.tok .rparT, l2)]] none) := by
      dsimp [alt1]
      rw [hInput]
      simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
    obtain ⟨eo, hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2] hAlt1
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx, alts] using hChoice
  · obtain ⟨sp1, xs, rfl, hheadsp1, hmap1⟩ := children_cons hprod
    obtain ⟨y, xs2, rfl, hheady, hmap2⟩ := children_cons hmap1
    obtain ⟨sp2, zs, rfl, hheadsp2, hmapzs⟩ := children_cons hmap2
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe sp1 ++ realFringe y ++ realFringe sp2 =
        pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨p1, pRest, hp1, hfrsp1, hRest⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp1)
        (realFringe y ++ realFringe sp2)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨l1, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp1 hfrsp1.symm
    obtain ⟨pY, p2, hpRest, hfry, hfrsp2⟩ :=
      map_eq_append_split CompleteTK pRest (realFringe y) (realFringe sp2)
        (by simpa [List.append_assoc] using hRest)
    obtain ⟨l2, rfl, hp2eq⟩ := leaf_of_head_tok hheadsp2 hfrsp2.symm
    have hpfx : pfx = (.lparT, l1) :: (pY ++ [(.rparT, l2)]) := by
      rw [hp1, hp1eq, hpRest, hp2eq]
      simp
    have hrelx : parsingRel y (mkNd (mkNT .nPtuple)
        [.leaf (.tok .lparT, l1), y, .leaf (.tok .rparT, l2)]) := by
      apply parsingRel_of_fringe_lt
      rw [hfringe, hpfx, ← hfry]
      simp only [List.length_map, List.length_cons, List.length_append,
        List.length_nil]
      omega
    let r1 : List (Token × Locs) := (.rparT, l2) :: sfx
    have hstopY : r1 ≠ [] → (holHd r1).1 ∈ stoppers .nPatternList := by
      intro _
      simpa [r1, holHd] using rpar_mem_stoppers_nPatternList
    have hyRaw := complete_child_auto
      (mkNd (mkNT .nPtuple)
        [.leaf (.tok .lparT, l1), y, .leaf (.tok .rparT, l2)])
      y ih hrelx .nPatternList (by complete_dom) pY r1 hvalidy
      (by simpa using hheady) hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ r1, pnt .nPatternList)
        (.success r1 [y] eoY) := by
      simpa [pnt] using hyRaw
    have hTok1 : PegEval cmlPEG
        (((.lparT, l1) :: (pY ++ r1)), tokeq .lparT)
        (.success (pY ++ r1) (mktokLf (.lparT, l1)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l1 (pY ++ r1)
    have hTok2 : PegEval cmlPEG (((.rparT, l2) :: sfx), tokeq .rparT)
        (.success sfx (mktokLf (.rparT, l2)) none) :=
      pegEval_tokeq_self cmlPEG .rparT l2 sfx
    have hTailSeq := peg_seql_single_success cmlPEG (tokeq .rparT) id hTok2
    have hYSeq := peg_seql_cons_success cmlPEG (pnt .nPatternList)
      [tokeq .rparT] id hyEval hTailSeq
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [pnt .nPatternList, tokeq .rparT] (bindNT .nPtuple) hTok1 hYSeq
    have hInput : pfx ++ sfx = (.lparT, l1) :: (pY ++ r1) := by
      rw [hpfx]
      dsimp [r1]
      simp [List.append_assoc]
    have hAlt2 : PegEval cmlPEG ((.lparT, l1) :: (pY ++ r1), alt2)
        (.success sfx [mkNd (mkNT .nPtuple)
          [.leaf (.tok .lparT, l1), y, .leaf (.tok .rparT, l2)]] none) := by
      dsimp [alt2]
      simpa [bindNT, bindNT0, mkNd, mktokLf, r1, List.append_assoc] using hAll
    have hpos : 0 < pY.length := by
      have h := rfringe_length_not_nullable cmlG (.nt (mkNT .nPatternList))
        y not_nullable_PatternList (by simpa using hheady) hvalidy
      rw [← hfry, List.length_map] at h
      exact h
    cases pY with
    | nil => simp at hpos
    | cons hd tl =>
      obtain ⟨tk, lY⟩ := hd
      have hfrCons : realFringe y =
          (Symbol.tok tk, lY) :: tl.map CompleteTK := by
        rw [← hfry]
        simp [CompleteTK]
      have hfirst : tk ∈ firstSet cmlG [.nt (mkNT .nPatternList)] := by
        have h := rfirstSet_nonempty_fringe y tk lY (tl.map CompleteTK)
          cmlG ⟨hfrCons, hvalidy⟩
        rw [hheady] at h
        exact h
      have hne : tk ≠ .rparT := by
        intro heq
        apply rpar_notin_firstSet_nPatternList
        simpa [heq] using hfirst
      have hRparFail : PegEval cmlPEG
          (((tk, lY) :: (tl ++ r1)), tokeq .rparT)
          (.failure lY cmlPEG.tokFalse) :=
        pegEval_tokeq_failure_ne (G := cmlPEG) .rparT hne
      have hTailFail : PegEval cmlPEG
          (((tk, lY) :: (tl ++ r1)), seqlCml [tokeq .rparT] id)
          (.failure lY cmlPEG.tokFalse) :=
        peg_seql_single_failure cmlPEG (tokeq .rparT) id hRparFail
      have hAlt1Fail : PegEval cmlPEG
          ((.lparT, l1) :: (((tk, lY) :: tl) ++ r1), alt1)
          (.failure lY cmlPEG.tokFalse) := by
        dsimp [alt1]
        exact peg_seql_cons_failure_of_tail cmlPEG (tokeq .lparT)
          [tokeq .rparT] (bindNT .nPtuple) hTok1 hTailFail
      obtain ⟨eo, hChoice⟩ := peg_choicel_prefix_success cmlPEG
        [alt1] alt2 [] (by
          intro b hb
          simp at hb
          subst b
          exact ⟨lY, cmlPEG.tokFalse, hAlt1Fail⟩) hAlt2
      refine ⟨eo, ?_⟩
      apply peg_nt_of_rule hlook
      simpa [hInput, alts] using hChoice

end Flapjack.CakeParser
