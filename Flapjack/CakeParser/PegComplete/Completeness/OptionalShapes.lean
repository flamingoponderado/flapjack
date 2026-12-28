module

public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes

@[expose] public section

/-! Shared rule-shape helpers for optional-tail completeness cases of
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem eval_tryPntSep_some_rule {Head SepN Tail N : Nonterminal}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head, tryCml (seqlCml [pnt SepN, pnt Tail] id)]
        (bindNT N))
    {i0 i1 i2 i3 : List (Token × Locs)}
    {eo1 eo3 : Option (Locs × List HolChar)} {x sp y : PT}
    (hx : PegEval cmlPEG (i0, pnt Head) (.success i1 [x] eo1))
    (hsep : ∃ eo2 : Option (Locs × List HolChar),
      PegEval cmlPEG (i1, pnt SepN) (.success i2 [sp] eo2))
    (hy : PegEval cmlPEG (i2, pnt Tail) (.success i3 [y] eo3)) :
    ∃ eo, PegEval cmlPEG (i0, .nt (mkNT N) id)
      (.success i3 [mkNd (mkNT N) [x, sp, y]] eo) := by
  obtain ⟨eo2, hsep⟩ := hsep
  have hTail := peg_seql_single_success cmlPEG (pnt Tail) id hy
  have hSeq := peg_seql_cons_success cmlPEG (pnt SepN) [pnt Tail] id
    hsep hTail
  have hTry := peg_try_success_of_success cmlPEG
    (seqlCml [pnt SepN, pnt Tail] id) hSeq
  have hTrySeq := peg_seql_single_success cmlPEG
    (tryCml (seqlCml [pnt SepN, pnt Tail] id)) id hTry
  have hAll := peg_seql_cons_success cmlPEG (pnt Head)
    [tryCml (seqlCml [pnt SepN, pnt Tail] id)] (bindNT N) hx hTrySeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

theorem eval_tryPntSep_none_rule {Head SepN Tail N : Nonterminal}
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head, tryCml (seqlCml [pnt SepN, pnt Tail] id)]
        (bindNT N))
    {i0 i1 : List (Token × Locs)}
    {eo1 : Option (Locs × List HolChar)} {x : PT}
    (hx : PegEval cmlPEG (i0, pnt Head) (.success i1 [x] eo1))
    (hFail : ∃ fl fe,
      PegEval cmlPEG (i1, seqlCml [pnt SepN, pnt Tail] id) (.failure fl fe)) :
    ∃ eo, PegEval cmlPEG (i0, .nt (mkNT N) id)
      (.success i1 [mkNd (mkNT N) [x]] eo) := by
  obtain ⟨fl, fe, hFail⟩ := hFail
  have hTry := peg_try_success_of_fail cmlPEG
    (seqlCml [pnt SepN, pnt Tail] id) hFail
  have hTrySeq := peg_seql_single_success cmlPEG
    (tryCml (seqlCml [pnt SepN, pnt Tail] id)) id hTry
  have hAll := peg_seql_cons_success cmlPEG (pnt Head)
    [tryCml (seqlCml [pnt SepN, pnt Tail] id)] (bindNT N) hx hTrySeq
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule hlook
  simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

/-- Completeness case for an `X (Sep Y)?` rule with a nonterminal separator. -/
theorem complete_tryPntSep_case (Head SepN Tail N : Nonterminal)
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head, tryCml (seqlCml [pnt SepN, pnt Tail] id)]
        (bindNT N))
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomSep : mkNT SepN ∈ cmlPEG.rules.dom)
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hSepMemG : (.nt (mkNT SepN) id) ∈ Gexprs cmlPEG)
    (hsubHead : stoppers N ⊆ stoppers Head)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepHead : ∀ t, t ∈ firstSet cmlG [.nt (mkNT SepN)] →
      t ∈ stoppers Head)
    (hsepNot : ∀ t, t ∈ stoppers N →
      t ∉ firstSet cmlG [.nt (mkNT SepN)])
    (hSepStop : stoppers SepN = Set.univ)
    (hnotNullHead : ¬ nullable cmlG [.nt (mkNT Head)])
    (hnotNullSep : ¬ nullable cmlG [.nt (mkNT SepN)])
    (hnotPeg0Sep : ¬ Peg0 cmlPEG (.nt (mkNT SepN) id))
    (hrankHead : ntRank (mkNT Head) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT Head)] ∨
      subs.map treeHead =
        [.nt (mkNT Head), .nt (mkNT SepN), .nt (mkNT Tail)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  rcases hprod with hprod | hprod
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfringe
    have hrelx : parsingRel x (mkNd (mkNT N) [x]) := by
      apply parsingRel_of_fringe_eq
      · simp [realFringe_mkNd, hfringex]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, hrankHead]
    have hstopHead : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Head :=
      fun hne => hsubHead (hstop hne)
    have hxRaw := complete_child_auto (mkNd (mkNT N) [x]) x ih hrelx Head
      hdomHead pfx sfx hvalidx (by simpa using hheadx) hstopHead hfringex
    obtain ⟨eo1, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (pfx ++ sfx, pnt Head)
        (.success sfx [x] eo1) := by
      simpa [pnt] using hxRaw
    have hfailSep : ∃ fl fe,
        PegEval cmlPEG (sfx, seqlCml [pnt SepN, pnt Tail] id)
          (.failure fl fe) := by
      obtain ⟨fl, fe, hf⟩ := nt_failure_of_notin SepN hnotPeg0Sep
        hSepMemG sfx (by
          intro hne hmem
          exact hsepNot _ (hstop hne) hmem)
      have hf' : PegEval cmlPEG (sfx, pnt SepN) (.failure fl fe) := by
        simpa [pnt] using hf
      exact ⟨fl, fe, peg_seql_cons_failure_of_head cmlPEG (pnt SepN)
        [pnt Tail] id hf'⟩
    exact eval_tryPntSep_none_rule hdom hruleF hxEval hfailSep
  · obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
    obtain ⟨sp, ys, rfl, hheadsp, hmap2⟩ := children_cons hmap1
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap2
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidsp : validLptree cmlG sp := hchildren sp (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfringeEq : realFringe x ++ realFringe sp ++ realFringe y =
        pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfringe
    obtain ⟨p1, p2, hp1, hfrx, hfrRest⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe x)
        (realFringe sp ++ realFringe y)
        (by simpa [List.append_assoc] using hfringeEq.symm)
    obtain ⟨p3, p4, hpRest, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK p2 (realFringe sp) (realFringe y) hfrRest
    have hpfx : pfx = p1 ++ p3 ++ p4 := by
      rw [hp1, hpRest, List.append_assoc]
    have hposSp : 0 < (realFringe sp).length := by
      have h := rfringe_length_not_nullable cmlG (.nt (mkNT SepN)) sp
        hnotNullSep (by simpa using hheadsp) hvalidsp
      exact h
    have hspne : realFringe sp ≠ [] := by
      intro hne
      rw [hne] at hposSp
      simp at hposSp
    have hposHead : 0 < (realFringe x).length := by
      have h := rfringe_length_not_nullable cmlG (.nt (mkNT Head)) x
        hnotNullHead (by simpa using hheadx) hvalidx
      exact h
    let parent : PT := mkNd (mkNT N) [x, sp, y]
    have hfrParentX : realFringe parent =
        realFringe x ++ (realFringe sp ++ realFringe y) := by
      dsimp [parent]
      simp [realFringe_mkNd]
    have hfrParentY : realFringe parent =
        (realFringe x ++ realFringe sp) ++ realFringe y := by
      rw [hfrParentX, List.append_assoc]
    have hrelx : parsingRel x parent := by
      apply parsingRel_of_extra_right hfrParentX
      intro hnil
      exact hspne (List.append_eq_nil_iff.mp hnil).1
    have hrelsp : parsingRel sp parent := by
      apply parsingRel_of_fringe_lt
      rw [hfrParentX]
      simp only [List.length_append]
      omega
    have hrely : parsingRel y parent := by
      apply parsingRel_of_extra_left hfrParentY
      intro hnil
      exact hspne (List.append_eq_nil_iff.mp hnil).2
    have hpos3 : 0 < p3.length := by
      have h := hposSp
      rw [← hfrsp, List.length_map] at h
      exact h
    cases p3 with
    | nil => simp at hpos3
    | cons hd3 tl3 =>
      obtain ⟨tk, l3⟩ := hd3
      have hfrspCons : realFringe sp =
          (Symbol.tok tk, l3) :: tl3.map CompleteTK := by
        rw [← hfrsp]
        simp [CompleteTK]
      have htkFirst : tk ∈ firstSet cmlG [.nt (mkNT SepN)] := by
        have h := rfirstSet_nonempty_fringe sp tk l3 (tl3.map CompleteTK) cmlG
          ⟨hfrspCons, hvalidsp⟩
        rw [hheadsp] at h
        exact h
      let sA : List (Token × Locs) :=
        ((tk, l3) :: tl3) ++ (p4 ++ sfx)
      have hstopHead : sA ≠ [] →
          (holHd sA).1 ∈ stoppers Head := by
        intro _
        dsimp [sA]
        simpa [holHd] using hsepHead tk htkFirst
      have hstopSep : (p4 ++ sfx) ≠ [] →
          (holHd (p4 ++ sfx)).1 ∈ stoppers SepN := by
        intro _
        rw [hSepStop]
        simp
      have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
        fun hne => hsubTail (hstop hne)
      have hxRaw := complete_child_auto parent x ih hrelx Head hdomHead
        p1 sA hvalidx (by simpa using hheadx) hstopHead hfrx.symm
      obtain ⟨eoX, hxRaw⟩ := hxRaw
      have hxEval : PegEval cmlPEG (p1 ++ sA, pnt Head)
          (.success sA [x] eoX) := by
        simpa [pnt] using hxRaw
      have hspRaw := complete_child_auto parent sp ih hrelsp SepN hdomSep
        ((tk, l3) :: tl3) (p4 ++ sfx) hvalidsp
        (by simpa using hheadsp) hstopSep hfrsp.symm
      obtain ⟨eoSp, hspRaw⟩ := hspRaw
      have hspEval : PegEval cmlPEG (sA, pnt SepN)
          (.success (p4 ++ sfx) [sp] eoSp) := by
        simpa [pnt, sA] using hspRaw
      have hyRaw := complete_child_auto parent y ih hrely Tail hdomTail
        p4 sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
      obtain ⟨eoY, hyRaw⟩ := hyRaw
      have hyEval : PegEval cmlPEG (p4 ++ sfx, pnt Tail)
          (.success sfx [y] eoY) := by
        simpa [pnt] using hyRaw
      have hxEval' : PegEval cmlPEG (pfx ++ sfx, pnt Head)
          (.success sA [x] eoX) := by
        have hpfxeq : pfx ++ sfx = p1 ++ sA := by
          dsimp [sA]
          rw [hpfx]
          simp [List.append_assoc]
        rw [hpfxeq]
        exact hxEval
      exact eval_tryPntSep_some_rule hdom hruleF hxEval'
        ⟨eoSp, hspEval⟩ hyEval

theorem peg_pegf_try_success {s : CmlRule}
    {f : List CmlPT → List CmlPT} {i0 i : List (Token × Locs)}
    {r : List CmlPT} {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, s) (.success i r eo)) :
    ∃ eo', PegEval cmlPEG (i0, pegfCml (tryCml s) f)
      (.success i (f r) eo') := by
  have htry := peg_try_success_of_success cmlPEG s h
  refine ⟨none, ?_⟩
  rw [peg_pegf_success_iff]
  exact ⟨r, eo, htry, rfl, rfl⟩

theorem peg_pegf_try_fail {s : CmlRule}
    {f : List CmlPT → List CmlPT} {i0 : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar}
    (h : PegEval cmlPEG (i0, s) (.failure fl fe)) :
    PegEval cmlPEG (i0, pegfCml (tryCml s) f)
      (.success i0 (f []) none) := by
  have htry := peg_try_success_of_fail cmlPEG s h
  rw [peg_pegf_success_iff]
  exact ⟨[], some (fl, fe), htry, rfl, rfl⟩

/-- Completeness case for `pegf (try (tok Tail))`. -/
theorem complete_pegf_try_tok_nt_case (tok : Token) (Tail N : Nonterminal)
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      pegfCml (tryCml (seqlCml [tokeq tok, pnt Tail] id)) (bindNT N))
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepNot : tok ∉ stoppers N)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [] ∨
      subs.map treeHead = [.tok tok, .nt (mkNT Tail)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  rcases hprod with hprod | hprod
  · have hsubs : subs = [] := by
      simpa using List.map_eq_nil_iff.mp hprod
    subst hsubs
    have hpfx : pfx = [] := by
      have hmap : pfx.map CompleteTK = [] := by
        simpa using hfringe.symm
      exact List.map_eq_nil_iff.mp hmap
    have hfailTok : ∃ fl fe,
        PegEval cmlPEG (sfx, tokeq tok) (.failure fl fe) := by
      cases sfx with
      | nil =>
        exact ⟨eof, cmlPEG.tokEof, pegEval_tokeq_failure_nil cmlPEG tok⟩
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hmem : tk ∈ stoppers N := by simpa [holHd] using hstop (by simp)
        have hne : tk ≠ tok := by
          intro heq
          apply hsepNot
          rwa [← heq]
        exact ⟨l, cmlPEG.tokFalse,
          pegEval_tokeq_failure_ne (G := cmlPEG) tok hne⟩
    obtain ⟨fl, fe, hfailTok⟩ := hfailTok
    have hfailSeq : PegEval cmlPEG
        (sfx, seqlCml [tokeq tok, pnt Tail] id) (.failure fl fe) :=
      peg_seql_cons_failure_of_head cmlPEG (tokeq tok) [pnt Tail] id
        hfailTok
    have hpegf := peg_pegf_try_fail (f := bindNT N) hfailSeq
    have hpair : ∃ eo, PegEval cmlPEG
        (pfx ++ sfx, .nt (mkNT N) id) (.success sfx [mkNd (mkNT N) []] eo) := by
      refine ⟨none, ?_⟩
      apply peg_nt_of_rule hlook
      rw [hpfx, List.nil_append]
      simpa [bindNT, bindNT0, mkNd] using hpegf
    exact hpair
  · obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfringeEq : realFringe sp ++ realFringe y = pfx.map CompleteTK := by
      simpa using hfringe
    obtain ⟨pT, pY, hpT, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe y)
        hfringeEq.symm
    obtain ⟨l, rfl, hpTeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    have hpfx : pfx = (tok, l) :: pY := by
      rw [hpT, hpTeq]
      rfl
    have hfrParentY : realFringe (mkNd (mkNT N)
        [.leaf (.tok tok, l), y]) =
        realFringe (.leaf (.tok tok, l) : PT) ++ realFringe y := by
      rw [realFringe_mkNd]
      simp [realFringe]
    have hrely : parsingRel y (mkNd (mkNT N) [.leaf (.tok tok, l), y]) := by
      apply parsingRel_of_extra_left hfrParentY
      intro hnil
      simp [realFringe] at hnil
    have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
      fun hne => hsubTail (hstop hne)
    have hyRaw := complete_child_auto
      (mkNd (mkNT N) [.leaf (.tok tok, l), y]) y ih hrely Tail hdomTail
      pY sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt Tail)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hTok : PegEval cmlPEG
        (((tok, l) :: (pY ++ sfx)), tokeq tok)
        (.success (pY ++ sfx) (mktokLf (tok, l)) none) :=
      pegEval_tokeq_self cmlPEG tok l (pY ++ sfx)
    have hTailSeq := peg_seql_single_success cmlPEG (pnt Tail) id hyEval
    have hSeq := peg_seql_cons_success cmlPEG (tokeq tok)
      [pnt Tail] id hTok hTailSeq
    obtain ⟨eoPeg, hPegf⟩ := peg_pegf_try_success (f := bindNT N) hSeq
    refine ⟨eoPeg, ?_⟩
    apply peg_nt_of_rule hlook
    have hinput : pfx ++ sfx =
        (tok, l) :: (pY ++ sfx) := by
      rw [hpfx]
      simp
    rw [hinput]
    simpa [bindNT, bindNT0, mkNd, mktokLf] using hPegf

/-- Completeness case for `X?` with a token-headed sequence. -/
theorem complete_optTokTail_case (tok : Token) (Tail N : Nonterminal)
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      choicelCml [seqlCml [tokeq tok, pnt Tail] (bindNT N),
        pegfCml (.empty []) (bindNT N)])
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepNot : tok ∉ stoppers N)
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [] ∨
      subs.map treeHead = [.tok tok, .nt (mkNT Tail)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  rcases hprod with hprod | hprod
  · have hsubs : subs = [] := by
      simpa using List.map_eq_nil_iff.mp hprod
    subst hsubs
    have hpfx : pfx = [] := by
      have hmap : pfx.map CompleteTK = [] := by
        simpa using hfringe.symm
      exact List.map_eq_nil_iff.mp hmap
    have hfailTok : ∃ fl fe,
        PegEval cmlPEG (sfx, tokeq tok) (.failure fl fe) := by
      cases sfx with
      | nil =>
        exact ⟨eof, cmlPEG.tokEof, pegEval_tokeq_failure_nil cmlPEG tok⟩
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hmem : tk ∈ stoppers N := by simpa [holHd] using hstop (by simp)
        have hne : tk ≠ tok := by
          intro heq
          apply hsepNot
          rwa [← heq]
        exact ⟨l, cmlPEG.tokFalse,
          pegEval_tokeq_failure_ne (G := cmlPEG) tok hne⟩
    obtain ⟨fl, fe, hfailTok⟩ := hfailTok
    have hfailSeq : PegEval cmlPEG
        (sfx, seqlCml [tokeq tok, pnt Tail] (bindNT N)) (.failure fl fe) :=
      peg_seql_cons_failure_of_head cmlPEG (tokeq tok) [pnt Tail]
        (bindNT N) hfailTok
    have hAlt2 : PegEval cmlPEG
        (sfx, pegfCml (.empty []) (bindNT N))
        (.success sfx [mkNd (mkNT N) []] none) := by
      rw [peg_pegf_success_iff]
      refine ⟨[], none, ?_, ?_, rfl⟩
      · exact (peg_eval_empty cmlPEG sfx [] (.success sfx [] none)).mpr rfl
      · simp [bindNT, bindNT0, mkNd]
    have htailChoice : ∃ eo',
        PegEval cmlPEG (sfx, choicelCml [pegfCml (.empty []) (bindNT N)])
          (.success sfx [mkNd (mkNT N) []] eo') := by
      refine ⟨none, ?_⟩
      exact (peg_choicel_cons_success_iff cmlPEG sfx
        (pegfCml (.empty []) (bindNT N)) [] sfx [mkNd (mkNT N) []] none).mpr
        (Or.inl hAlt2)
    have hruleSuccess : ∃ eo, PegEval cmlPEG
        (sfx, choicelCml [seqlCml [tokeq tok, pnt Tail] (bindNT N),
          pegfCml (.empty []) (bindNT N)])
        (.success sfx [mkNd (mkNT N) []] eo) :=
      peg_choicel_cons_exists_success_of_fail cmlPEG
        (seqlCml [tokeq tok, pnt Tail] (bindNT N))
        [pegfCml (.empty []) (bindNT N)] hfailSeq htailChoice
    obtain ⟨eo, hruleSuccess⟩ := hruleSuccess
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hpfx, List.nil_append]
    exact hruleSuccess
  · obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfringeEq : realFringe sp ++ realFringe y = pfx.map CompleteTK := by
      simpa using hfringe
    obtain ⟨pT, pY, hpT, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe sp) (realFringe y)
        hfringeEq.symm
    obtain ⟨l, rfl, hpTeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    have hpfx : pfx = (tok, l) :: pY := by
      rw [hpT, hpTeq]
      rfl
    have hfrParentY : realFringe (mkNd (mkNT N)
        [.leaf (.tok tok, l), y]) =
        realFringe (.leaf (.tok tok, l) : PT) ++ realFringe y := by
      rw [realFringe_mkNd]
      simp [realFringe]
    have hrely : parsingRel y (mkNd (mkNT N) [.leaf (.tok tok, l), y]) := by
      apply parsingRel_of_extra_left hfrParentY
      intro hnil
      simp [realFringe] at hnil
    have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
      fun hne => hsubTail (hstop hne)
    have hyRaw := complete_child_auto
      (mkNd (mkNT N) [.leaf (.tok tok, l), y]) y ih hrely Tail hdomTail
      pY sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt Tail)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hTok : PegEval cmlPEG
        (((tok, l) :: (pY ++ sfx)), tokeq tok)
        (.success (pY ++ sfx) (mktokLf (tok, l)) none) :=
      pegEval_tokeq_self cmlPEG tok l (pY ++ sfx)
    have hTailSeq := peg_seql_single_success cmlPEG (pnt Tail) id hyEval
    have hSeq := peg_seql_cons_success cmlPEG (tokeq tok)
      [pnt Tail] (bindNT N) hTok hTailSeq
    have hinput : pfx ++ sfx = (tok, l) :: (pY ++ sfx) := by
      rw [hpfx]
      simp
    have hAlt1 : PegEval cmlPEG
        (((tok, l) :: (pY ++ sfx)),
          seqlCml [tokeq tok, pnt Tail] (bindNT N))
        (.success sfx [mkNd (mkNT N) [.leaf (.tok tok, l), y]] none) := by
      simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hSeq
    have hChoice : ∃ eo', PegEval cmlPEG
        (((tok, l) :: (pY ++ sfx)),
          choicelCml [seqlCml [tokeq tok, pnt Tail] (bindNT N),
            pegfCml (.empty []) (bindNT N)])
        (.success sfx [mkNd (mkNT N) [.leaf (.tok tok, l), y]] eo') := by
      refine ⟨none, ?_⟩
      exact (peg_choicel_cons_success_iff cmlPEG
        (((tok, l) :: (pY ++ sfx)))
        (seqlCml [tokeq tok, pnt Tail] (bindNT N))
        [pegfCml (.empty []) (bindNT N)] sfx
        [mkNd (mkNT N) [.leaf (.tok tok, l), y]] none).mpr (Or.inl hAlt1)
    obtain ⟨eo, hChoice⟩ := hChoice
    refine ⟨eo, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hinput]
    exact hChoice

/-- Completeness case for an `X (Y)?` rule with a single nonterminal tail. -/
theorem complete_optTail_case (Head Tail N : Nonterminal)
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      seqlCml [pnt Head, tryCml (pnt Tail)] (bindNT N))
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hTailMemG : (.nt (mkNT Tail) id) ∈ Gexprs cmlPEG)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hHeadStop : stoppers Head = Set.univ)
    (hTailNotIn : ∀ t, t ∈ stoppers N →
      t ∉ firstSet cmlG [.nt (mkNT Tail)])
    (hnotPeg0Tail : ¬ Peg0 cmlPEG (.nt (mkNT Tail) id))
    (hnotNullHead : ¬ nullable cmlG [.nt (mkNT Head)])
    (hnotNullTail : ¬ nullable cmlG [.nt (mkNT Tail)])
    (hrankHead : ntRank (mkNT Head) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT Head)] ∨
      subs.map treeHead = [.nt (mkNT Head), .nt (mkNT Tail)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  rcases hprod with hprod | hprod
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hfringex : realFringe x = pfx.map CompleteTK := by
      simpa using hfringe
    have hrelx : parsingRel x (mkNd (mkNT N) [x]) := by
      apply parsingRel_of_fringe_eq
      · simp [realFringe_mkNd, hfringex]
      · rw [hheadx]
        simp [treeHead_mkNd, parsingHeadRank, hrankHead]
    have hxRaw := complete_child_auto (mkNd (mkNT N) [x]) x ih hrelx
      Head hdomHead pfx sfx hvalidx (by simpa using hheadx)
      (fun _ => by
        rw [hHeadStop]
        simp) hfringex
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (pfx ++ sfx, pnt Head)
        (.success sfx [x] eoX) := by
      simpa [pnt] using hxRaw
    have hfailTail : ∃ fl fe,
        PegEval cmlPEG (sfx, pnt Tail) (.failure fl fe) := by
      obtain ⟨fl, fe, hf⟩ := nt_failure_of_notin Tail hnotPeg0Tail
        hTailMemG sfx (by
          intro hne hmem
          exact hTailNotIn _ (hstop hne) hmem)
      exact ⟨fl, fe, by simpa [pnt] using hf⟩
    obtain ⟨fl, fe, hfailTail⟩ := hfailTail
    have htryTail := peg_try_success_of_fail cmlPEG (pnt Tail) hfailTail
    have htailSeq := peg_seql_single_success cmlPEG
      (tryCml (pnt Tail)) id htryTail
    have hAll := peg_seql_cons_success cmlPEG (pnt Head)
      [tryCml (pnt Tail)] (bindNT N) hxEval htailSeq
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll
  · obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfringeEq : realFringe x ++ realFringe y = pfx.map CompleteTK := by
      simpa using hfringe
    obtain ⟨p1, p2, hp1, hfrx, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe x) (realFringe y)
        hfringeEq.symm
    have hpfx : pfx = p1 ++ p2 := hp1
    have hposx : 0 < (realFringe x).length := by
      exact rfringe_length_not_nullable cmlG (.nt (mkNT Head)) x
        hnotNullHead (by simpa using hheadx) hvalidx
    have hposy : 0 < (realFringe y).length := by
      exact rfringe_length_not_nullable cmlG (.nt (mkNT Tail)) y
        hnotNullTail (by simpa using hheady) hvalidy
    have hxne : realFringe x ≠ [] := by
      intro h
      rw [h] at hposx
      simp at hposx
    have hyne : realFringe y ≠ [] := by
      intro h
      rw [h] at hposy
      simp at hposy
    let parent : PT := mkNd (mkNT N) [x, y]
    have hfrParent : realFringe parent =
        realFringe x ++ realFringe y := by
      dsimp [parent]
      simp [realFringe_mkNd]
    have hrelx : parsingRel x parent := by
      apply parsingRel_of_extra_right hfrParent
      intro hnil
      exact hyne hnil
    have hrely : parsingRel y parent := by
      apply parsingRel_of_extra_left hfrParent
      intro hnil
      exact hxne hnil
    have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
      fun hne => hsubTail (hstop hne)
    have hstopHead : (p2 ++ sfx) ≠ [] →
        (holHd (p2 ++ sfx)).1 ∈ stoppers Head := by
      intro _
      rw [hHeadStop]
      simp
    have hxRaw := complete_child_auto parent x ih hrelx Head hdomHead
      p1 (p2 ++ sfx) hvalidx (by simpa using hheadx) hstopHead hfrx.symm
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (p1 ++ (p2 ++ sfx), pnt Head)
        (.success (p2 ++ sfx) [x] eoX) := by
      simpa [pnt] using hxRaw
    have hyRaw := complete_child_auto parent y ih hrely Tail hdomTail
      p2 sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (p2 ++ sfx, pnt Tail)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have htryTail := peg_try_success_of_success cmlPEG (pnt Tail) hyEval
    have htailSeq := peg_seql_single_success cmlPEG
      (tryCml (pnt Tail)) id htryTail
    have hAll := peg_seql_cons_success cmlPEG (pnt Head)
      [tryCml (pnt Tail)] (bindNT N) hxEval htailSeq
    have hinput : pfx ++ sfx = p1 ++ (p2 ++ sfx) := by
      rw [hpfx]
      simp [List.append_assoc]
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hinput]
    simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hAll

/-- Completeness case for `pegf (try (H T))` with two nonterminals. -/
theorem complete_pegf_try_nt_nt_case (Head Tail N : Nonterminal)
    (hdom : mkNT N ∈ cmlPEG.rules.dom)
    (hruleF : holFapply cmlPEG.rules (mkNT N) =
      pegfCml (tryCml (seqlCml [pnt Head, pnt Tail] id)) (bindNT N))
    (hdomHead : mkNT Head ∈ cmlPEG.rules.dom)
    (hdomTail : mkNT Tail ∈ cmlPEG.rules.dom)
    (hHeadMemG : (.nt (mkNT Head) id) ∈ Gexprs cmlPEG)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hHeadStop : stoppers Head = Set.univ)
    (hstopNotin : ∀ t, t ∈ stoppers N →
      t ∉ firstSet cmlG [.nt (mkNT Head)])
    (hnotPeg0Head : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hnotNullHead : ¬ nullable cmlG [.nt (mkNT Head)])
    (hrankHead : ntRank (mkNT Head) < ntRank (mkNT N))
    (subs : List PT) (ih : CompleteBelow (mkNd (mkNT N) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [] ∨
      subs.map treeHead = [.nt (mkNT Head), .nt (mkNT Tail)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT N) id)
      (.success sfx [mkNd (mkNT N) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  have hlook := cmlPEG_lookup_of_holFapply hdom hruleF
  rcases hprod with hprod | hprod
  · have hsubs : subs = [] := by
      simpa using List.map_eq_nil_iff.mp hprod
    subst hsubs
    have hpfx : pfx = [] := by
      have hmap : pfx.map CompleteTK = [] := by
        simpa using hfringe.symm
      exact List.map_eq_nil_iff.mp hmap
    have hfailSeq : ∃ fl fe,
        PegEval cmlPEG (sfx, seqlCml [pnt Head, pnt Tail] id)
          (.failure fl fe) := by
      obtain ⟨fl, fe, hf⟩ := nt_failure_of_notin Head hnotPeg0Head
        hHeadMemG sfx (by
          intro hne hmem
          exact hstopNotin _ (hstop hne) hmem)
      have hf' : PegEval cmlPEG (sfx, pnt Head) (.failure fl fe) := by
        simpa [pnt] using hf
      exact ⟨fl, fe, peg_seql_cons_failure_of_head cmlPEG (pnt Head)
        [pnt Tail] id hf'⟩
    obtain ⟨fl, fe, hfailSeq⟩ := hfailSeq
    have hpegf := peg_pegf_try_fail (f := bindNT N) hfailSeq
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hpfx, List.nil_append]
    simpa [bindNT, bindNT0, mkNd] using hpegf
  · obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap1
    have hzs : zs = [] := children_nil hmapzs
    subst zs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfringeEq : realFringe x ++ realFringe y = pfx.map CompleteTK := by
      simpa using hfringe
    obtain ⟨p1, p2, hp1, hfrx, hfry⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe x) (realFringe y)
        hfringeEq.symm
    have hpfx : pfx = p1 ++ p2 := hp1
    have hposx : 0 < (realFringe x).length := by
      exact rfringe_length_not_nullable cmlG (.nt (mkNT Head)) x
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
    have hstopTail : sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail :=
      fun hne => hsubTail (hstop hne)
    have hstopHead : (p2 ++ sfx) ≠ [] →
        (holHd (p2 ++ sfx)).1 ∈ stoppers Head := by
      intro _
      rw [hHeadStop]
      simp
    have hxRaw := complete_child_auto parent x ih hrelx Head hdomHead
      p1 (p2 ++ sfx) hvalidx (by simpa using hheadx) hstopHead hfrx.symm
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (p1 ++ (p2 ++ sfx), pnt Head)
        (.success (p2 ++ sfx) [x] eoX) := by
      simpa [pnt] using hxRaw
    have hyRaw := complete_child_auto parent y ih hrely Tail hdomTail
      p2 sfx hvalidy (by simpa using hheady) hstopTail hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (p2 ++ sfx, pnt Tail)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have htailSeq := peg_seql_single_success cmlPEG (pnt Tail) id hyEval
    have hSeq := peg_seql_cons_success cmlPEG (pnt Head)
      [pnt Tail] id hxEval htailSeq
    obtain ⟨eoPeg, hPegf⟩ := peg_pegf_try_success (f := bindNT N) hSeq
    have hinput : pfx ++ sfx = p1 ++ (p2 ++ sfx) := by
      rw [hpfx]
      simp [List.append_assoc]
    refine ⟨eoPeg, ?_⟩
    apply peg_nt_of_rule hlook
    rw [hinput]
    simpa [bindNT, bindNT0, mkNd, List.append_assoc] using hPegf

end Flapjack.CakeParser
