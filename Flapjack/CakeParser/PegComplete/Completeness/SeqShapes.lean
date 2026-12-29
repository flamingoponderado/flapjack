module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes

@[expose] public section

/-! Shared fixed-sequence completeness case lemmas. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- Completeness case for a `tok1 N1 tok2 N2` sequence. -/
theorem complete_tok_nt_tok_nt_case {N N1 N2 : Nonterminal}
    {tok1 tok2 : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [tokeq tok1, pnt N1, tokeq tok2, pnt N2] (bindNT N))
    (hdom1 : mkNT N1 ∈ cmlPEG.rules.dom)
    (hdom2 : mkNT N2 ∈ cmlPEG.rules.dom)
    (hstopTok2 : tok2 ∈ stoppers N1)
    (hsubN2 : stoppers N ⊆ stoppers N2)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead =
      [.tok tok1, .nt (mkNT N1), .tok tok2, .nt (mkNT N2)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨sp1, xs, rfl, hheadsp1, hmap1⟩ := children_cons hprod
  obtain ⟨x, xs2, rfl, hheadx, hmap2⟩ := children_cons hmap1
  obtain ⟨sp2, xs3, rfl, hheadsp2, hmap3⟩ := children_cons hmap2
  obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap3
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hvalidy : validLptree cmlG y := hchildren y (by simp)
  have hfrEq : realFringe sp1 ++ realFringe x ++ realFringe sp2 ++ realFringe y =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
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
    map_eq_append_split CompleteTK pRest2 (realFringe sp2) (realFringe y) hRest2
  obtain ⟨l2, rfl, hpTok2eq⟩ := leaf_of_head_tok hheadsp2 hfrsp2.symm
  have hpfx : pfx = (tok1, l1) :: (pX ++ ((tok2, l2) :: pY)) := by
    rw [hp1, hp1eq, hpRest, hptok, hpTok2eq]
    simp
  have hfrEq' : realFringe (.leaf (.tok tok1, l1)) ++ realFringe x ++
      realFringe (.leaf (.tok tok2, l2)) ++ realFringe y = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  let parent : PT := mkNd (mkNT N)
    [.leaf (.tok tok1, l1), x, .leaf (.tok tok2, l2), y]
  have hfrParent : realFringe parent = pfx.map CompleteTK := by
    dsimp [parent]
    rw [realFringe_mkNd]
    simpa [List.append_assoc] using hfrEq'
  have hrelx : parsingRel x parent := by
    apply parsingRel_of_fringe_lt
    rw [hfrParent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  have hrely : parsingRel y parent := by
    apply parsingRel_of_fringe_lt
    rw [hfrParent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  let r1 : List (Token × Locs) := (tok2, l2) :: (pY ++ sfx)
  have hstopN1 : r1 ≠ [] → (holHd r1).1 ∈ stoppers N1 := by
    intro _
    simpa [r1, holHd] using hstopTok2
  have hfringex : realFringe x = pX.map CompleteTK := hfrx.symm
  have hxRaw := complete_child_auto parent x ih hrelx N1 hdom1 pX r1
    hvalidx (by simpa using hheadx) hstopN1 hfringex
  obtain ⟨eoX, hxRaw⟩ := hxRaw
  have hxEval : PegEval cmlPEG (pX ++ r1, pnt N1)
      (.success r1 [x] eoX) := by
    simpa [pnt] using hxRaw
  have hstopN2 : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N2 :=
    fun hne => hsubN2 (hstop hne)
  have hfringey : realFringe y = pY.map CompleteTK := hfry.symm
  have hyRaw := complete_child_auto parent y ih hrely N2 hdom2 pY sfx
    hvalidy (by simpa using hheady) hstopN2 hfringey
  obtain ⟨eoY, hyRaw⟩ := hyRaw
  have hyEval : PegEval cmlPEG (pY ++ sfx, pnt N2)
      (.success sfx [y] eoY) := by
    simpa [pnt] using hyRaw
  have hTok1 : PegEval cmlPEG
      (((tok1, l1) :: (pX ++ r1)), tokeq tok1)
      (.success (pX ++ r1) (mktokLf (tok1, l1)) none) :=
    pegEval_tokeq_self cmlPEG tok1 l1 (pX ++ r1)
  have hTok2 : PegEval cmlPEG
      (((tok2, l2) :: (pY ++ sfx)), tokeq tok2)
      (.success (pY ++ sfx) (mktokLf (tok2, l2)) none) :=
    pegEval_tokeq_self cmlPEG tok2 l2 (pY ++ sfx)
  have hYSeq := peg_seql_single_success cmlPEG (pnt N2) id hyEval
  have hTok2Seq := peg_seql_cons_success cmlPEG (tokeq tok2) [pnt N2] id
    hTok2 hYSeq
  have hXSeq := peg_seql_cons_success cmlPEG (pnt N1)
    [tokeq tok2, pnt N2] id hxEval hTok2Seq
  have hAll := peg_seql_cons_success cmlPEG (tokeq tok1)
    [pnt N1, tokeq tok2, pnt N2] (bindNT N) hTok1 hXSeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  have hinput : pfx ++ sfx = (tok1, l1) :: (pX ++ r1) := by
    rw [hpfx]
    simp [r1, List.append_assoc]
  rw [hinput]
  simpa [bindNT, bindNT0, mkNd, mktokLf, r1, List.append_assoc] using hAll

/-- Completeness case for a `tok1 N1 tok2` sequence. -/
theorem complete_tok_nt_tok_case {N N1 : Nonterminal} {tok1 tok2 : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [tokeq tok1, pnt N1, tokeq tok2] (bindNT N))
    (hdom1 : mkNT N1 ∈ cmlPEG.rules.dom)
    (hstopTok2 : tok2 ∈ stoppers N1)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.tok tok1, .nt (mkNT N1), .tok tok2]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨sp1, xs, rfl, hheadsp1, hmap1⟩ := children_cons hprod
  obtain ⟨x, xs2, rfl, hheadx, hmap2⟩ := children_cons hmap1
  obtain ⟨sp2, zs, rfl, hheadsp2, hmapzs⟩ := children_cons hmap2
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hfrEq : realFringe sp1 ++ realFringe x ++ realFringe sp2 =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  obtain ⟨p1, pRest, hp1, hfrsp1, hRest⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe sp1)
      (realFringe x ++ realFringe sp2)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨l1, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp1 hfrsp1.symm
  obtain ⟨pX, pOct, hpRest, hfrx, hfrsp2⟩ :=
    map_eq_append_split CompleteTK pRest (realFringe x) (realFringe sp2)
      (by simpa [List.append_assoc] using hRest)
  obtain ⟨l2, rfl, hpOct⟩ := leaf_of_head_tok hheadsp2 hfrsp2.symm
  have hpfx : pfx = (tok1, l1) :: (pX ++ [(tok2, l2)]) := by
    rw [hp1, hp1eq, hpRest, hpOct]
    simp
  have hfrEq' : realFringe (.leaf (.tok tok1, l1)) ++ realFringe x ++
      realFringe (.leaf (.tok tok2, l2) : PT) = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  let r1 : List (Token × Locs) := (tok2, l2) :: sfx
  have hrelx : parsingRel x (mkNd (mkNT N)
      [.leaf (.tok tok1, l1), x, .leaf (.tok tok2, l2)]) := by
    apply parsingRel_of_fringe_lt
    have hfparent : realFringe (mkNd (mkNT N)
        [.leaf (.tok tok1, l1), x, .leaf (.tok tok2, l2)]) = pfx.map CompleteTK := by
      rw [realFringe_mkNd]
      simpa [List.append_assoc] using hfrEq'
    rw [hfparent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  have hstopN1 : r1 ≠ [] → (holHd r1).1 ∈ stoppers N1 := by
    intro _
    simpa [r1, holHd] using hstopTok2
  have hxRaw := complete_child_auto
    (mkNd (mkNT N) [.leaf (.tok tok1, l1), x, .leaf (.tok tok2, l2)])
    x ih hrelx N1 hdom1 pX r1 hvalidx (by simpa using hheadx) hstopN1
    hfrx.symm
  obtain ⟨eoX, hxRaw⟩ := hxRaw
  have hxEval : PegEval cmlPEG (pX ++ r1, pnt N1)
      (.success r1 [x] eoX) := by
    simpa [pnt] using hxRaw
  have hTok1 : PegEval cmlPEG
      (((tok1, l1) :: (pX ++ r1)), tokeq tok1)
      (.success (pX ++ r1) (mktokLf (tok1, l1)) none) :=
    pegEval_tokeq_self cmlPEG tok1 l1 (pX ++ r1)
  have hTok2 : PegEval cmlPEG (((tok2, l2) :: sfx), tokeq tok2)
      (.success sfx (mktokLf (tok2, l2)) none) :=
    pegEval_tokeq_self cmlPEG tok2 l2 sfx
  have hTok2Seq := peg_seql_single_success cmlPEG (tokeq tok2) id hTok2
  have hXSeq := peg_seql_cons_success cmlPEG (pnt N1)
    [tokeq tok2] id hxEval hTok2Seq
  have hAll := peg_seql_cons_success cmlPEG (tokeq tok1)
    [pnt N1, tokeq tok2] (bindNT N) hTok1 hXSeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  have hinput : pfx ++ sfx = (tok1, l1) :: (pX ++ r1) := by
    rw [hpfx]
    simp [r1, List.append_assoc]
  rw [hinput]
  simpa [bindNT, bindNT0, mkNd, mktokLf, r1, List.append_assoc] using hAll

/-- Completeness case for a `tok1 N1` sequence. -/
theorem complete_tok_nt_case {N N1 : Nonterminal} {tok1 : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [tokeq tok1, pnt N1] (bindNT N))
    (hdom1 : mkNT N1 ∈ cmlPEG.rules.dom)
    (hsubN1 : stoppers N ⊆ stoppers N1)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.tok tok1, .nt (mkNT N1)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprod
  obtain ⟨x, zs, rfl, hheadx, hmapzs⟩ := children_cons hmap1
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hfrEq : realFringe sp ++ realFringe x = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  obtain ⟨p1, pRest, hp1, hfrsp, hfrx⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe x)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨l1, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
  have hpfx : pfx = (tok1, l1) :: pRest := by
    rw [hp1, hp1eq]
    rfl
  have hfrEq' : realFringe (.leaf (.tok tok1, l1)) ++ realFringe x =
      pfx.map CompleteTK := by
    simpa using hfringe
  have hrelx : parsingRel x (mkNd (mkNT N)
      [.leaf (.tok tok1, l1), x]) := by
    apply parsingRel_of_fringe_lt
    have hfparent : realFringe (mkNd (mkNT N)
        [.leaf (.tok tok1, l1), x]) = pfx.map CompleteTK := by
      rw [realFringe_mkNd]
      simpa using hfrEq'
    rw [hfparent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  have hstopN1 : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N1 :=
    fun hne => hsubN1 (hstop hne)
  have hxRaw := complete_child_auto
    (mkNd (mkNT N) [.leaf (.tok tok1, l1), x]) x ih hrelx N1 hdom1
    pRest sfx hvalidx (by simpa using hheadx) hstopN1 hfrx.symm
  obtain ⟨eoX, hxRaw⟩ := hxRaw
  have hxEval : PegEval cmlPEG (pRest ++ sfx, pnt N1)
      (.success sfx [x] eoX) := by
    simpa [pnt] using hxRaw
  have hTok1 : PegEval cmlPEG (((tok1, l1) :: (pRest ++ sfx)), tokeq tok1)
      (.success (pRest ++ sfx) (mktokLf (tok1, l1)) none) :=
    pegEval_tokeq_self cmlPEG tok1 l1 (pRest ++ sfx)
  have hXSeq := peg_seql_single_success cmlPEG (pnt N1) id hxEval
  have hAll := peg_seql_cons_success cmlPEG (tokeq tok1)
    [pnt N1] (bindNT N) hTok1 hXSeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  have hinput : pfx ++ sfx = (tok1, l1) :: (pRest ++ sfx) := by
    rw [hpfx]
    simp
  rw [hinput]
  simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll

/-- Completeness case for an `N1 N2 tok N3` sequence. -/
theorem complete_nt_nt_tok_nt_case {N N1 N2 N3 : Nonterminal} {tok : Token}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt N1, pnt N2, tokeq tok, pnt N3] (bindNT N))
    (hdom1 : mkNT N1 ∈ cmlPEG.rules.dom)
    (hdom2 : mkNT N2 ∈ cmlPEG.rules.dom)
    (hdom3 : mkNT N3 ∈ cmlPEG.rules.dom)
    (hN1stop : stoppers N1 = Set.univ)
    (hstopTok : tok ∈ stoppers N2)
    (hsubN3 : stoppers N ⊆ stoppers N3)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead =
      [.nt (mkNT N1), .nt (mkNT N2), .tok tok, .nt (mkNT N3)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨x1, xs1, rfl, hhead1, hmap1⟩ := children_cons hprod
  obtain ⟨x2, xs2, rfl, hhead2, hmap2⟩ := children_cons hmap1
  obtain ⟨sp, xs3, rfl, hheadsp, hmap3⟩ := children_cons hmap2
  obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap3
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalid1 : validLptree cmlG x1 := hchildren x1 (by simp)
  have hvalid2 : validLptree cmlG x2 := hchildren x2 (by simp)
  have hvalidy : validLptree cmlG y := hchildren y (by simp)
  have hfrEq : realFringe x1 ++ realFringe x2 ++ realFringe sp ++ realFringe y =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  obtain ⟨p1, pRest1, hp1, hfr1, hRest1⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe x1)
      (realFringe x2 ++ realFringe sp ++ realFringe y)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨p2, pRest2, hpRest1, hfr2, hRest2⟩ :=
    map_eq_append_split CompleteTK pRest1 (realFringe x2)
      (realFringe sp ++ realFringe y)
      (by simpa [List.append_assoc] using hRest1)
  obtain ⟨pTok, pY, hpRest2, hfrsp, hfry⟩ :=
    map_eq_append_split CompleteTK pRest2 (realFringe sp) (realFringe y) hRest2
  obtain ⟨l, rfl, hpTokeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
  have hpfx : pfx = p1 ++ (p2 ++ ((tok, l) :: pY)) := by
    rw [hp1, hpRest1, hpRest2, hpTokeq]
    simp
  have hfrEq' : realFringe x1 ++ realFringe x2 ++
      realFringe (.leaf (.tok tok, l)) ++ realFringe y = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  let parent : PT := mkNd (mkNT N)
    [x1, x2, .leaf (.tok tok, l), y]
  have hfrParent : realFringe parent = pfx.map CompleteTK := by
    dsimp [parent]
    rw [realFringe_mkNd]
    simpa [List.append_assoc] using hfrEq'
  have hrel1 : parsingRel x1 parent := by
    apply parsingRel_of_fringe_lt
    rw [hfrParent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  have hrel2 : parsingRel x2 parent := by
    apply parsingRel_of_fringe_lt
    rw [hfrParent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  have hrely : parsingRel y parent := by
    apply parsingRel_of_fringe_lt
    rw [hfrParent, ← hfrEq']
    simp only [realFringe, List.length_append, List.length_cons, List.length_nil]
    omega
  let r1 : List (Token × Locs) := p2 ++ ((tok, l) :: (pY ++ sfx))
  let r2 : List (Token × Locs) := (tok, l) :: (pY ++ sfx)
  have hstop1 : r1 ≠ [] → (holHd r1).1 ∈ stoppers N1 := by
    intro _
    rw [hN1stop]
    simp
  have hx1Raw := complete_child_auto parent x1 ih hrel1 N1 hdom1 p1 r1
    hvalid1 (by simpa using hhead1) hstop1 hfr1.symm
  obtain ⟨eo1, hx1Raw⟩ := hx1Raw
  have hx1Eval : PegEval cmlPEG (p1 ++ r1, pnt N1)
      (.success r1 [x1] eo1) := by
    simpa [pnt] using hx1Raw
  have hstop2 : r2 ≠ [] → (holHd r2).1 ∈ stoppers N2 := by
    intro _
    simpa [r2, holHd] using hstopTok
  have hx2Raw := complete_child_auto parent x2 ih hrel2 N2 hdom2 p2 r2
    hvalid2 (by simpa using hhead2) hstop2 hfr2.symm
  obtain ⟨eo2, hx2Raw⟩ := hx2Raw
  have hx2Eval : PegEval cmlPEG (p2 ++ r2, pnt N2)
      (.success r2 [x2] eo2) := by
    simpa [pnt] using hx2Raw
  have hstop3 : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N3 :=
    fun hne => hsubN3 (hstop hne)
  have hyRaw := complete_child_auto parent y ih hrely N3 hdom3 pY sfx
    hvalidy (by simpa using hheady) hstop3 hfry.symm
  obtain ⟨eoY, hyRaw⟩ := hyRaw
  have hyEval : PegEval cmlPEG (pY ++ sfx, pnt N3)
      (.success sfx [y] eoY) := by
    simpa [pnt] using hyRaw
  have hTok : PegEval cmlPEG (((tok, l) :: (pY ++ sfx)), tokeq tok)
      (.success (pY ++ sfx) (mktokLf (tok, l)) none) :=
    pegEval_tokeq_self cmlPEG tok l (pY ++ sfx)
  have hYSeq := peg_seql_single_success cmlPEG (pnt N3) id hyEval
  have hTokSeq := peg_seql_cons_success cmlPEG (tokeq tok) [pnt N3] id
    hTok hYSeq
  have hX2Seq := peg_seql_cons_success cmlPEG (pnt N2)
    [tokeq tok, pnt N3] id hx2Eval hTokSeq
  have hAll := peg_seql_cons_success cmlPEG (pnt N1)
    [pnt N2, tokeq tok, pnt N3] (bindNT N) hx1Eval hX2Seq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  have hinput : pfx ++ sfx = p1 ++ r1 := by
    rw [hpfx]
    simp [r1, List.append_assoc]
  rw [hinput]
  have hx1Eval' : PegEval cmlPEG (p1 ++ r1, pnt N1)
      (.success r1 [x1] eo1) := hx1Eval
  have hx2Eval' : PegEval cmlPEG (p2 ++ r2, pnt N2)
      (.success r2 [x2] eo2) := by
    simpa [r1, r2, List.append_assoc] using hx2Eval
  have hAll' : PegEval cmlPEG (p1 ++ r1,
      seqlCml [pnt N1, pnt N2, tokeq tok, pnt N3] (bindNT N))
      (.success sfx [mkNd (mkNT N) [x1, x2, .leaf (.tok tok, l), y]] none) := by
    simpa [r1, r2, bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll
  exact hAll'

/-- Completeness case for an `N1 N2` sequence whose first child stops on any
    token. -/
theorem complete_nt_nt_case {N N1 N2 : Nonterminal}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt N1, pnt N2] (bindNT N))
    (hdom1 : mkNT N1 ∈ cmlPEG.rules.dom)
    (hdom2 : mkNT N2 ∈ cmlPEG.rules.dom)
    (hHeadStop : stoppers N1 = Set.univ)
    (hsubN2 : stoppers N ⊆ stoppers N2)
    (hnotNullHead : ¬ nullable cmlG [.nt (mkNT N1)])
    (hrankHead : ntRank (mkNT N1) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT N1), .nt (mkNT N2)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
  obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hvalidy : validLptree cmlG y := hchildren y (by simp)
  have hfringeEq : realFringe x ++ realFringe y = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  obtain ⟨p1, p2, hp1, hfrx, hfry⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe x) (realFringe y)
      hfringeEq.symm
  have hpfx : pfx = p1 ++ p2 := hp1
  have hposx : 0 < (realFringe x).length := by
    exact rfringe_length_not_nullable cmlG (.nt (mkNT N1)) x
      hnotNullHead (by simpa using hheadx) hvalidx
  have hxne : realFringe x ≠ [] := by
    intro h
    rw [h] at hposx
    simp at hposx
  let parent : PT := mkNd (mkNT N) [x, y]
  have hfrParent : realFringe parent =
      realFringe x ++ realFringe y := by
    dsimp [parent]
    simp [realFringe_mkNd]
  have hrelx : parsingRel x parent := by
    by_cases hynil : realFringe y = []
    · apply parsingRel_of_fringe_eq
      · rw [hfrParent, hynil, List.append_nil]
      · rw [hheadx]
        have hpar : treeHead parent = .nt (mkNT N) := treeHead_mkNd _ _
        rw [hpar]
        simp [parsingHeadRank, hrankHead]
    · apply parsingRel_of_extra_right hfrParent
      exact hynil
  have hrely : parsingRel y parent := by
    apply parsingRel_of_extra_left hfrParent
    intro hnil
    exact hxne hnil
  have hstopHead : (p2 ++ sfx) ≠ [] →
      (holHd (p2 ++ sfx)).1 ∈ stoppers N1 := by
    intro _
    rw [hHeadStop]
    simp
  have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N2 :=
    fun hne => hsubN2 (hstop hne)
  have hxRaw := complete_child_auto parent x ih hrelx N1 hdom1
    p1 (p2 ++ sfx) hvalidx (by simpa using hheadx) hstopHead hfrx.symm
  obtain ⟨eoX, hxRaw⟩ := hxRaw
  have hxEval : PegEval cmlPEG (p1 ++ (p2 ++ sfx), pnt N1)
      (.success (p2 ++ sfx) [x] eoX) := by
    simpa [pnt] using hxRaw
  have hyRaw := complete_child_auto parent y ih hrely N2 hdom2
    p2 sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
  obtain ⟨eoY, hyRaw⟩ := hyRaw
  have hyEval : PegEval cmlPEG (p2 ++ sfx, pnt N2)
      (.success sfx [y] eoY) := by
    simpa [pnt] using hyRaw
  have htailSeq := peg_seql_single_success cmlPEG (pnt N2) id hyEval
  have hAll := peg_seql_cons_success cmlPEG (pnt N1)
    [pnt N2] (bindNT N) hxEval htailSeq
  have hinput : pfx ++ sfx = p1 ++ (p2 ++ sfx) := by
    rw [hpfx]
    simp [List.append_assoc]
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule (cmlPEG_lookup_of_holFapply hdom hruleF)
  rw [hinput]
  simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

end Flapjack.CakeParser
