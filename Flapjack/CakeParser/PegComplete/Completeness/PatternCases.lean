module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes
public import Flapjack.CakeParser.PegComplete.PatternMonoCore
public import Flapjack.CakeParser.PegComplete.PatternMonoCases
public import Flapjack.CakeParser.PegComplete.PappComplete

@[expose] public section

/-! Completeness cases for the pattern nonterminals of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem complete_nPas (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPas) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPas) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPas)
    (hfringe : realFringe (mkNd (mkNT .nPas) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPas) id)
      (.success sfx [mkNd (mkNT .nPas) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Pas
  have hprod : subs.map treeHead =
      [.nt (mkNT .nV), .tok .asT, .nt (mkNT .nPcons)] ∨
      subs.map treeHead = [.nt (mkNT .nPcons)] := by
    simpa using hprodF
  let inner : CmlRule := seqlCml [pnt .nV, tokeq .asT] id
  have hruleF : holFapply cmlPEG.rules (mkNT .nPas) =
      seqlCml [tryCml inner, pnt .nPcons] (bindNT .nPas) := by
    rw [holFapply_of_lookup cmlPEG_rules_nPas, nPasRule_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod
  · obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
    obtain ⟨sp, xs2, rfl, hheadsp, hmap2⟩ := children_cons hmap1
    obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap2
    have hzs : zs = [] := children_nil hmapzs
    subst hzs
    have hvalidx : validLptree cmlG x := hchildren x (by simp)
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfrEq : realFringe x ++ realFringe sp ++ realFringe y =
        pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrflat
    obtain ⟨p1, pRest, hp1, hfrx, hRest⟩ :=
      map_eq_append_split CompleteTK pfx (realFringe x)
        (realFringe sp ++ realFringe y)
        (by simpa [List.append_assoc] using hfrEq.symm)
    obtain ⟨p2, p3, hpRest, hfrsp, hfry⟩ :=
      map_eq_append_split CompleteTK pRest (realFringe sp) (realFringe y)
        hRest
    obtain ⟨l, rfl, hp2eq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
    have hpfx : pfx = p1 ++ ((.asT, l) :: p3) := by
      rw [hp1, hpRest, hp2eq]
      simp
    have hfrEq' : realFringe x ++ realFringe (.leaf (.tok .asT, l)) ++
        realFringe y = pfx.map CompleteTK := by
      simpa [List.append_assoc] using hfrEq
    let parent : PT := mkNd (mkNT .nPas)
      [x, .leaf (.tok .asT, l), y]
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
    have hstopX : ((.asT, l) :: (p3 ++ sfx)) ≠ [] →
        (holHd ((.asT, l) :: (p3 ++ sfx))).1 ∈ stoppers .nV := by
      intro _
      simp [holHd, stoppers]
    have hxRaw := complete_child_auto parent x ih hrelx .nV
      (by complete_dom) p1 ((.asT, l) :: (p3 ++ sfx)) hvalidx
      (by simpa using hheadx) hstopX hfrx.symm
    obtain ⟨eoX, hxRaw⟩ := hxRaw
    have hxEval : PegEval cmlPEG (p1 ++ ((.asT, l) :: (p3 ++ sfx)),
        pnt .nV) (.success ((.asT, l) :: (p3 ++ sfx)) [x] eoX) := by
      simpa [pnt] using hxRaw
    have hTokAsT : PegEval cmlPEG
        (((.asT, l) :: (p3 ++ sfx)), tokeq .asT)
        (.success (p3 ++ sfx) (mktokLf (.asT, l)) none) :=
      pegEval_tokeq_self cmlPEG .asT l (p3 ++ sfx)
    have hTokSeq := peg_seql_single_success cmlPEG (tokeq .asT) id hTokAsT
    have hInnerSeq := peg_seql_cons_success cmlPEG (pnt .nV)
      [tokeq .asT] id hxEval hTokSeq
    have hTry : PegEval cmlPEG (p1 ++ ((.asT, l) :: (p3 ++ sfx)),
        tryCml inner) (.success (p3 ++ sfx)
          [x, .leaf (.tok .asT, l)] none) := by
      have h := peg_try_success_of_success cmlPEG inner hInnerSeq
      simpa [inner, mktokLf] using h
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons :=
      fun hne => stoppers_nPas_subset_nPcons (hstop hne)
    have hyRaw := complete_child_auto parent y ih hrely .nPcons
      (by complete_dom) p3 sfx hvalidy (by simpa using hheady)
      hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (p3 ++ sfx, pnt .nPcons)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hySeq := peg_seql_single_success cmlPEG (pnt .nPcons) id hyEval
    have hAll := peg_seql_cons_success cmlPEG (tryCml inner)
      [pnt .nPcons] (bindNT .nPas) hTry hySeq
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    have hinput : pfx ++ sfx = p1 ++ ((.asT, l) :: (p3 ++ sfx)) := by
      rw [hpfx]
      simp [List.append_assoc]
    rw [hinput]
    simpa [inner, bindNT, bindNT0, mkNd, mkNT, mktokLf,
      List.append_assoc] using hAll
  · obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hprod
    have hzs : zs = [] := children_nil hmapzs
    subst hzs
    have hvalidy : validLptree cmlG y := hchildren y (by simp)
    have hfry : realFringe y = pfx.map CompleteTK := by
      simpa using hfrflat
    let parent : PT := mkNd (mkNT .nPas) [y]
    have hrel : parsingRel y parent := by
      apply parsingRel_of_fringe_eq
      · dsimp [parent]
        simp [hfry, hfringe]
      · rw [hheady]
        have hpar : treeHead parent = .nt (mkNT .nPas) := treeHead_mkNd _ _
        rw [hpar]
        simp [parsingHeadRank, ntRank]
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons :=
      fun hne => stoppers_nPas_subset_nPcons (hstop hne)
    have hyRaw := complete_child_auto parent y ih hrel .nPcons
      (by complete_dom) pfx sfx hvalidy (by simpa using hheady)
      hstopY hfry
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pfx ++ sfx, pnt .nPcons)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    let rulePas : CmlRule := seqlCml [tryCml inner, pnt .nPcons]
      (bindNT .nPas)
    have hlookRule : cmlPEG.rules.lookup (mkNT .nPas) = some rulePas := by
      rw [cmlPEG_rules_nPas, nPasRule_unfold]
    have hmemInner : inner ∈ Gexprs cmlPEG := by
      refine mem_Gexprs_of_lookup_subexprs (N := .nPas) (rule := rulePas)
        hlookRule ?_
      simp [rulePas, inner, subexprs, choicelCml, seqlCml, tryCml, pegfCml,
        pnt]
    have hInnerFail : ∃ fl fe,
        PegEval cmlPEG (pfx ++ sfx, inner) (.failure fl fe) := by
      obtain ⟨res, hres⟩ := cmlPEG_total (pfx ++ sfx) inner hmemInner
      cases res with
      | failure fl fe => exact ⟨fl, fe, hres⟩
      | success i r eo =>
        have hparts := (pegEval_seqlCml_cons_some cmlPEG (pfx ++ sfx)
          (pnt .nV) [tokeq .asT] id i r eo).mp hres
        obtain ⟨i1, rh, rt, eo1, hV, hTail, hresEq⟩ := hparts
        rw [pegEval_seqlCml_single] at hTail
        obtain ⟨iTok, rhTok, eoTok, hTok, hiEq, hrEq, heoEq⟩ := hTail
        rw [pegEval_tokeq_success] at hTok
        obtain ⟨lAs, restAs, hi1As, hiTok, hrTokEq, heoTokEq⟩ := hTok
        have hVnt : PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nV) id)
            (.success i1 rh eo1) := by
          simpa [pnt] using hV
        have hAsStops : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nPcons := by
          intro _
          rw [hi1As]
          simp [holHd, stoppers, firstSet_nV, firstSet_nConstructorName]
        obtain ⟨r1, eo1', hPcons1⟩ := pattern_nV_nCons
          (i := pfx ++ sfx) (j := i1) (r := rh) (eo := eo1)
          ⟨hVnt, hAsStops⟩
        have hYnt : PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPcons) id)
            (.success sfx [y] eoY) := by
          simpa [pnt] using hyEval
        have hdet := peg_det_success cmlPEG hPcons1 hYnt
        simp only [PegResult.success.injEq] at hdet
        obtain ⟨hsfx_i1, -, -⟩ := hdet
        have hi1_ne : i1 ≠ [] := by
          rw [hi1As]
          simp
        have hsfx_ne : sfx ≠ [] := by
          intro h
          apply hi1_ne
          rw [← hsfx_i1, h]
        have hhead : (holHd sfx).1 = .asT := by
          rw [hsfx_i1, hi1As]
          simp [holHd]
        have hmem := hstop hsfx_ne
        rw [hhead] at hmem
        exact (asT_notin_stoppers_nPas hmem).elim
    have hySeq := peg_seql_single_success cmlPEG (pnt .nPcons) id hyEval
    obtain ⟨fl, fe, hInnerFail⟩ := hInnerFail
    have hTry := peg_try_success_of_fail cmlPEG inner hInnerFail
    have hAll := peg_seql_cons_success cmlPEG (tryCml inner)
      [pnt .nPcons] (bindNT .nPas) hTry hySeq
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    simpa [inner, bindNT, bindNT0, mkNd, mkNT, List.append_assoc]
      using hAll

theorem complete_nPbase (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPbase) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPbase)
    (hfringe : realFringe (mkNd (mkNT .nPbase) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPbase) id)
      (.success sfx [mkNd (mkNT .nPbase) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Pbase
  have hprod : subs.map treeHead = [.nt (mkNT .nV)] ∨
      subs.map treeHead = [.nt (mkNT .nConstructorName)] ∨
      (∃ i, subs.map treeHead = [.tok (.intT i)]) ∨
      (∃ m, subs.map treeHead = [.tok (.stringT m)]) ∨
      (∃ c, subs.map treeHead = [.tok (.charT c)]) ∨
      subs.map treeHead = [.nt (mkNT .nPtuple)] ∨
      subs.map treeHead = [.tok .underbarT] ∨
      subs.map treeHead = [.tok .lbrackT, .tok .rbrackT] ∨
      subs.map treeHead =
        [.tok .lbrackT, .nt (mkNT .nPatternList), .tok .rbrackT] ∨
      subs.map treeHead = [.tok .opT, .nt (mkNT .nOpID)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPbase) =
      pegfCml (choicelCml [
        pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id]) (bindNT .nPbase) := by
    rw [holFapply_of_lookup cmlPEG_rules_nPbase, nPbaseRule_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod | ⟨i, hprod⟩ | ⟨m, hprod⟩ |
      ⟨c, hprod⟩ | hprod | hprod | hprod | hprod | hprod
  · obtain ⟨x, eo, hsubs, hx⟩ := eval_single_pnt_alt (N := .nPbase)
      (N1 := .nV) (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    subst hsubs
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase) (pre := [])
      (a := pnt .nV)
      (suffix := [pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      (by
        intro b hb
        simp at hb) hx
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nPbase) (X := .nConstructorName) hvalid hfringe
      (by simpa using hprod) not_nullable_ConstructorName
    have hnotV := ctor_head_notin_nV hfirst
    obtain ⟨x, eo, hsubs, hx⟩ := eval_single_pnt_alt (N := .nPbase)
      (N1 := .nConstructorName) (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    subst hsubs
    have hpre : ∀ b ∈ ([pnt .nV] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      rw [hpfx, List.cons_append]
      exact nV_fail_of_notin (tk := tk) (l := l) (rest := rest ++ sfx) hnotV
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV]) (a := pnt .nConstructorName)
      (suffix := [.tok isInt mktokLf, .tok isString mktokLf,
        .tok isCharT mktokLf, pnt .nPtuple, tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      hpre hx
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isInt (.intT i) = true := by simp [isInt]
    obtain ⟨hnotV, hnotC, hnotP, hStr, hChar, _, _, _⟩ :=
      isInt_head_facts hP
    have hAlt : PegEval cmlPEG (pfx ++ sfx, .tok isInt mktokLf)
        (.success sfx (mktokLf (.intT i, l)) none) := by
      rw [hpfx]
      exact (peg_eval_tok_SOME cmlPEG (((.intT i, l) :: sfx)) isInt
        mktokLf sfx (mktokLf (.intT i, l)) none).mpr
        ⟨.intT i, l, hP, rfl, rfl, rfl⟩
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.intT i) (l) (sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName])
      (a := .tok isInt mktokLf)
      (suffix := [.tok isString mktokLf, .tok isCharT mktokLf,
        pnt .nPtuple, tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      hpre hAlt
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isString (.stringT m) = true := by simp [isString]
    obtain ⟨hnotV, hnotC, hnotP, hInt, hChar, _, _, _⟩ :=
      isString_head_facts hP
    have hAlt : PegEval cmlPEG (pfx ++ sfx, .tok isString mktokLf)
        (.success sfx (mktokLf (.stringT m, l)) none) := by
      rw [hpfx]
      exact (peg_eval_tok_SOME cmlPEG (((.stringT m, l) :: sfx)) isString
        mktokLf sfx (mktokLf (.stringT m, l)) none).mpr
        ⟨.stringT m, l, hP, rfl, rfl, rfl⟩
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.stringT m) (l) (sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf])
      (a := .tok isString mktokLf)
      (suffix := [.tok isCharT mktokLf, pnt .nPtuple, tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      hpre hAlt
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hP : isCharT (.charT c) = true := by simp [isCharT]
    obtain ⟨hnotV, hnotC, hnotP, hInt, hStr, _, _, _⟩ :=
      isCharT_head_facts hP
    have hAlt : PegEval cmlPEG (pfx ++ sfx, .tok isCharT mktokLf)
        (.success sfx (mktokLf (.charT c, l)) none) := by
      rw [hpfx]
      exact (peg_eval_tok_SOME cmlPEG (((.charT c, l) :: sfx)) isCharT
        mktokLf sfx (mktokLf (.charT c, l)) none).mpr
        ⟨.charT c, l, hP, rfl, rfl, rfl⟩
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf, .tok isString mktokLf] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.charT c) (l) (sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf])
      (a := .tok isCharT mktokLf)
      (suffix := [pnt .nPtuple, tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      hpre hAlt
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nPbase) (X := .nPtuple) hvalid hfringe
      (by simpa using hprod) not_nullable_Ptuple
    have htk : tk = .lparT := by
      rw [firstSet_nPtuple] at hfirst
      simpa using hfirst
    subst htk
    obtain ⟨x, eo, hsubs, hx⟩ := eval_single_pnt_alt (N := .nPbase)
      (N1 := .nPtuple) (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    subst hsubs
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf, .tok isString mktokLf,
        .tok isCharT mktokLf] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.lparT) (l) (rest ++ sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf])
      (a := pnt .nPtuple)
      (suffix := [tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      hpre hx
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprod hfrflat
    have hAlt : PegEval cmlPEG (pfx ++ sfx, tokeq .underbarT)
        (.success sfx (mktokLf (.underbarT, l)) none) := by
      rw [hpfx]
      exact pegEval_tokeq_self cmlPEG .underbarT l sfx
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf, .tok isString mktokLf,
        .tok isCharT mktokLf, pnt .nPtuple] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.underbarT) (l) (sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple])
      (a := tokeq .underbarT)
      (suffix := [seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
      hpre hAlt
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPbase)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo8, hAlt⟩ := eval_tok_opt_nt_tok_alt (N := .nPbase)
      (Inner := .nPatternList) (tok1 := .lbrackT) (tok2 := .rbrackT)
      (f := id) (hdomInner := by complete_dom)
      (hstopTok2 := rbrack_mem_stoppers_nPatternList)
      (hnotFirst := rbrack_notin_firstSet_nPatternList)
      (hmemInner := mem_Gexprs_nPatternList)
      (hnotPeg0Inner := notPeg0_nPatternList)
      subs ih hvalid pfx sfx hfringe (Or.inl hprod)
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf, .tok isString mktokLf,
        .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.lbrackT) (l) (rest ++ sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT])
      (a := seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
        tokeq .rbrackT] id)
      (suffix := [seqlCml [tokeq .opT, pnt .nOpID] id]) hpre hAlt
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPbase)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo8, hAlt⟩ := eval_tok_opt_nt_tok_alt (N := .nPbase)
      (Inner := .nPatternList) (tok1 := .lbrackT) (tok2 := .rbrackT)
      (f := id) (hdomInner := by complete_dom)
      (hstopTok2 := rbrack_mem_stoppers_nPatternList)
      (hnotFirst := rbrack_notin_firstSet_nPatternList)
      (hmemInner := mem_Gexprs_nPatternList)
      (hnotPeg0Inner := notPeg0_nPatternList)
      subs ih hvalid pfx sfx hfringe (Or.inr hprod)
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf, .tok isString mktokLf,
        .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.lbrackT) (l) (rest ++ sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT])
      (a := seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
        tokeq .rbrackT] id)
      (suffix := [seqlCml [tokeq .opT, pnt .nOpID] id]) hpre hAlt
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPbase)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo9, hAlt⟩ := eval_tok_nt_f_alt (N := .nPbase)
      (N1 := .nOpID) (tok1 := .opT) (f := id)
      (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
        .tok isInt mktokLf, .tok isString mktokLf,
        .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        pattern_alt_fail (.opT) (l) (rest ++ sfx)
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule hlook
    exact pegf_choicel_alt_success (N := .nPbase)
      (pre := [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id])
      (a := seqlCml [tokeq .opT, pnt .nOpID] id) (suffix := [])
      hpre hAlt

private noncomputable def nPappAction (pts : List CmlPT) : List CmlPT :=
  if pts.length = 1 then bindNT .nPapp (bindNT .nPbase pts)
  else match pts with
    | [] => []
    | [_] => []
    | _ => ptPapply pts

private theorem nPappFirstAlt_eq : nPappFirstAlt =
    seqlCml [pnt .nConstructorName, .rpt (pnt .nPbase) List.flatten]
      nPappAction := by
  rw [nPappFirstAlt_unfold]
  rfl

private theorem nPapp_action_cons (cpt y : PT) (l : List PT) :
    nPappAction (cpt :: (l ++ [y])) =
      [bindNT0 .nPapp
        [l.foldl (fun pcpt bpt => bindNT0 .nPConApp [pcpt, bpt])
          (bindNT0 .nPConApp [cpt]), y]] := by
  unfold nPappAction
  have hlen : (cpt :: (l ++ [y])).length ≠ 1 := by
    simp only [List.length_cons, List.length_append]
    omega
  simp only [hlen, ↓reduceIte]
  cases l with
  | nil =>
    simp [ptPapply, ptPapply0, bindNT, bindNT0]
  | cons a as =>
    simp only [List.cons_append]
    simp only [ptPapply]
    change ptPapply0 (bindNT0 .nPConApp [cpt]) ((a :: as) ++ [y]) = _
    rw [ptPapply0_foldl]

private theorem nPappFirstAlt_fail_of_head {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT .nConstructorName)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, nPappFirstAlt)
      (.failure fl fe) := by
  obtain ⟨fl, fe, hp⟩ := ctor_fail_of_notin (tk := tk) (l := l)
    (rest := rest) hnot
  refine ⟨fl, fe, ?_⟩
  rw [nPappFirstAlt_unfold]
  exact peg_seql_cons_failure_of_head cmlPEG (pnt .nConstructorName)
    [.rpt (pnt .nPbase) List.flatten] _ hp

theorem complete_nPapp (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPapp) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPapp) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPapp)
    (hfringe : realFringe (mkNd (mkNT .nPapp) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPapp) id)
      (.success sfx [mkNd (mkNT .nPapp) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Papp
  have hprod : subs.map treeHead =
      [.nt (mkNT .nPConApp), .nt (mkNT .nPbase)] ∨
      subs.map treeHead = [.nt (mkNT .nPbase)] := by
    simpa using hprodF
  have hruleF : holFapply cmlPEG.rules (mkNT .nPapp) =
      choicelCml [nPappFirstAlt,
        pegfCml (pnt .nPbase) (bindNT .nPapp)] := by
    rw [holFapply_of_lookup cmlPEG_rules_nPapp, nPappRule_unfold]
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  have hstopNotin : sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [.nt (mkNT .nPbase)] := by
    intro hne hmem
    have hm := hstop hne
    rw [stoppers_nPapp_eq] at hm
    exact hm hmem
  rcases hprod with hprod | hprod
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
    let parent : PT := mkNd (mkNT .nPapp) [x, y]
    have hfrParentMap : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      rw [realFringe_mkNd]
      simpa [List.append_assoc] using hfrEq
    have hxpos : 0 < (realFringe x).length :=
      rfringe_length_not_nullable cmlG (.nt (mkNT .nPConApp)) x
        not_nullable_PConApp (by simpa using hheadx) hvalidx
    have hxne : realFringe x ≠ [] := by
      intro h
      rw [h] at hxpos
      simp at hxpos
    have hrely : parsingRel y parent := by
      apply parsingRel_of_extra_left (extra := realFringe x)
      · dsimp [parent]
        simp [realFringe_mkNd]
      · exact hxne
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPbase := by
      intro _
      simp [stoppers]
    have hyRaw := complete_child_auto parent y ih hrely .nPbase
      (by complete_dom) pY sfx hvalidy (by simpa using hheady)
      hstopY hfry.symm
    obtain ⟨eoY, hyRaw⟩ := hyRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nPbase)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hStep : ∀ (pt' : PT) (pfx' : List (Token × Locs))
        (N : Nonterminal) (sfx' : List (Token × Locs)),
        pfx'.length < pfx.length ∧ validLptree cmlG pt' ∧
        mkNT N ∈ cmlPEG.rules.dom ∧ treeHead pt' = .nt (mkNT N) ∧
        realFringe pt' = pfx'.map (Prod.map Symbol.tok id) ∧
        (sfx' ≠ [] → (holHd sfx').1 ∈ stoppers N) →
        ∃ eo, PegEval cmlPEG (pfx' ++ sfx', .nt (mkNT N) id)
          (.success sfx' [pt'] eo) := by
      intro pt' pfx' N sfx' hp
      obtain ⟨hlt, hv, hdom, hh, hfr, hst⟩ := hp
      have hfr' : realFringe pt' = pfx'.map CompleteTK := by
        simpa [CompleteTK] using hfr
      have hrel : parsingRel pt' parent := by
        apply parsingRel_of_fringe_lt
        rw [hfr', hfrParentMap, List.length_map, List.length_map]
        exact hlt
      exact complete_child_auto parent pt' ih hrel N hdom pfx' sfx'
        hv hh hst hfr'
    have hBase : ∀ (pt' : PT) (sfx' : List (Token × Locs)),
        validLptree cmlG pt' ∧
        treeHead pt' = .nt (mkNT .nConstructorName) ∧
        realFringe pt' = pfx.map (Prod.map Symbol.tok id) →
        ∃ eo, PegEval cmlPEG (pfx ++ sfx', .nt (mkNT .nConstructorName) id)
          (.success sfx' [pt'] eo) := by
      intro pt' sfx' hp
      obtain ⟨hv, hh, hfr⟩ := hp
      have hfr' : realFringe pt' = pfx.map CompleteTK := by
        simpa [CompleteTK] using hfr
      have hrel : parsingRel pt' parent := by
        apply parsingRel_of_fringe_eq
        · rw [hfr', hfrParentMap]
        · rw [hh]
          have hpar : treeHead parent = .nt (mkNT .nPapp) :=
            treeHead_mkNd _ _
          rw [hpar]
          simp [parsingHeadRank, ntRank]
      exact complete_child_auto parent pt' ih hrel .nConstructorName
        (by complete_dom) pfx sfx' hv hh (fun _ => by simp [stoppers]) hfr'
    obtain ⟨cpt, i1, bpts, eo1, e2, hCon, hList, hxEq⟩ :=
      papp_complete pfx ⟨hStep, hBase⟩ pX x []
        ⟨⟨pY, hpfx.symm⟩, hvalidx, hheadx,
          by simpa [CompleteTK] using hfrx.symm,
          fun hne => (hne rfl).elim⟩
    obtain ⟨e', hListExt⟩ := extend_Pbase_list bpts i1 (pY ++ sfx) sfx
      [y] e2 eoY
      ⟨by simpa using hList, by simpa [pnt] using hyEval,
        fun hne hmem => hstopNotin hne hmem⟩
    have hCon' : PegEval cmlPEG (pX,
        .nt (mkNT .nConstructorName) id) (.success i1 [cpt] eo1) := by
      simpa using hCon
    have hConExt := nConstructorName_input_monotone pX i1 [cpt] eo1
      (pY ++ sfx) hCon'
    have hConExt' : PegEval cmlPEG (pfx ++ sfx, pnt .nConstructorName)
        (.success (i1 ++ (pY ++ sfx)) [cpt] eo1) := by
      have hinput : pfx ++ sfx = pX ++ (pY ++ sfx) := by
        rw [hpfx, List.append_assoc]
      rw [hinput]
      simpa [pnt] using hConExt
    have hRpt : PegEval cmlPEG (i1 ++ (pY ++ sfx),
        .rpt (pnt .nPbase) List.flatten)
        (.success sfx (List.flatten (bpts ++ [[y]])) (some e')) := by
      have hlistP : PegEvalList cmlPEG (i1 ++ (pY ++ sfx), pnt .nPbase)
          (sfx, bpts ++ [[y]], e') := by
        simpa [pnt] using hListExt
      exact peg_rpt_success_of_list cmlPEG (pnt .nPbase) List.flatten hlistP
    have hPappSeq := peg_seql_single_success cmlPEG
      (.rpt (pnt .nPbase) List.flatten) id hRpt
    have hAll := peg_seql_cons_success cmlPEG (pnt .nConstructorName)
      [.rpt (pnt .nPbase) List.flatten] nPappAction hConExt' hPappSeq
    have hpts : [cpt] ++ List.flatten (bpts ++ [[y]]) =
        cpt :: (List.flatten bpts ++ [y]) := by
      simp [List.flatten_append]
    have hxEq' : x =
        List.foldl (fun pcpt bpt => bindNT0 .nPConApp [pcpt, bpt])
          (bindNT0 .nPConApp [cpt]) (List.flatten bpts) := by
      rw [hxEq, ← bindNT0_lemma]
    have hact' : nPappAction (cpt :: (List.flatten bpts ++ [y])) =
        [mkNd (mkNT .nPapp) [x, y]] := by
      have h := nPapp_action_cons cpt y (List.flatten bpts)
      rw [h, ← hxEq', bindNT0_lemma]
    have hFirstAlt : PegEval cmlPEG (pfx ++ sfx, nPappFirstAlt)
        (.success sfx [mkNd (mkNT .nPapp) [x, y]] none) := by
      rw [nPappFirstAlt_eq]
      simpa [hpts, hact'] using hAll
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG nPappFirstAlt
      [pegfCml (pnt .nPbase) (bindNT .nPapp)] hFirstAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    exact hChoice
  · obtain ⟨bpt, zs, rfl, hheadbpt, hmapzs⟩ := children_cons hprod
    have hzs : zs = [] := children_nil hmapzs
    subst hzs
    have hvalidbpt : validLptree cmlG bpt := hchildren bpt (by simp)
    have hfringebpt : realFringe bpt = pfx.map CompleteTK := by
      simpa using hfrflat
    obtain ⟨subsB, rfl⟩ := treeHead_nt_mkNode bpt .nPbase pfx
      ⟨hheadbpt, hvalidbpt, by simpa [CompleteTK] using hfringebpt⟩
    have hvalidB : validLptree cmlG (mkNd (mkNT .nPbase) subsB) :=
      hvalidbpt
    have hheadB : treeHead (mkNd (mkNT .nPbase) subsB) =
        .nt (mkNT .nPbase) := hheadbpt
    have hfringeB : realFringe (mkNd (mkNT .nPbase) subsB) =
        pfx.map CompleteTK := hfringebpt
    have hrelB : parsingRel (mkNd (mkNT .nPbase) subsB)
        (mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) subsB]) := by
      apply parsingRel_of_fringe_eq
      · simp [realFringe_mkNd]
      · rw [hheadB]
        have hpar : treeHead (mkNd (mkNT .nPapp)
            [mkNd (mkNT .nPbase) subsB]) = .nt (mkNT .nPapp) :=
          treeHead_mkNd _ _
        rw [hpar]
        simp [parsingHeadRank, ntRank]
    have hbptRaw := complete_child_auto
      (mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) subsB])
      (mkNd (mkNT .nPbase) subsB) ih hrelB .nPbase (by complete_dom)
      pfx sfx hvalidB (by simpa using hheadB) (fun _ => by simp [stoppers])
      hfringeB
    obtain ⟨eoB, hbptEval⟩ := hbptRaw
    have finishNotCN : ∀ (tk : Token) (l : Locs)
        (rest : List (Token × Locs)),
        pfx = (tk, l) :: rest →
        tk ∉ firstSet cmlG [.nt (mkNT .nConstructorName)] →
        ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPapp) id)
          (.success sfx [mkNd (mkNT .nPapp)
            [mkNd (mkNT .nPbase) subsB]] eo) := by
      intro tk l rest hpfx hnot
      obtain ⟨fl, fe, hfailFirst⟩ := nPappFirstAlt_fail_of_head
        (tk := tk) (l := l) (rest := rest ++ sfx) hnot
      have hfailFirst' : PegEval cmlPEG (pfx ++ sfx, nPappFirstAlt)
          (.failure fl fe) := by
        rw [hpfx, List.cons_append]
        exact hfailFirst
      have hbptPnt : PegEval cmlPEG (pfx ++ sfx, pnt .nPbase)
          (.success sfx [mkNd (mkNT .nPbase) subsB] eoB) := by
        simpa [pnt] using hbptEval
      have hSecond : PegEval cmlPEG (pfx ++ sfx,
          pegfCml (pnt .nPbase) (bindNT .nPapp))
          (.success sfx [mkNd (mkNT .nPapp)
            [mkNd (mkNT .nPbase) subsB]] none) := by
        rw [peg_pegf_success_iff]
        exact ⟨[mkNd (mkNT .nPbase) subsB], eoB, hbptPnt,
          by simp [bindNT, bindNT0, mkNd, mkNT], rfl⟩
      obtain ⟨eo', hChoice⟩ := choicel_succ_second cmlPEG nPappFirstAlt
        (pegfCml (pnt .nPbase) (bindNT .nPapp))
        ⟨fl, fe, hfailFirst'⟩ hSecond
      refine ⟨eo', ?_⟩
      apply peg_nt_of_rule hlook
      exact hChoice
    obtain ⟨hprodBF, hchildrenB, hfrflatB⟩ :=
      complete_node_parts hvalidB hfringeB cmlG_fapply_Pbase
    have hprodB : subsB.map treeHead = [.nt (mkNT .nV)] ∨
        subsB.map treeHead = [.nt (mkNT .nConstructorName)] ∨
        (∃ i, subsB.map treeHead = [.tok (.intT i)]) ∨
        (∃ m, subsB.map treeHead = [.tok (.stringT m)]) ∨
        (∃ c, subsB.map treeHead = [.tok (.charT c)]) ∨
        subsB.map treeHead = [.nt (mkNT .nPtuple)] ∨
        subsB.map treeHead = [.tok .underbarT] ∨
        subsB.map treeHead = [.tok .lbrackT, .tok .rbrackT] ∨
        subsB.map treeHead =
          [.tok .lbrackT, .nt (mkNT .nPatternList), .tok .rbrackT] ∨
        subsB.map treeHead = [.tok .opT, .nt (mkNT .nOpID)] := by
      simpa using hprodBF
    rcases hprodB with hprodB | hprodB | ⟨i, hprodB⟩ | ⟨m, hprodB⟩ |
        ⟨c, hprodB⟩ | hprodB | hprodB | hprodB | hprodB | hprodB
    · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
        (N := .nPbase) (X := .nV) hvalidB hfringeB hprodB
        not_nullable_V
      have hnotCN : tk ∉ firstSet cmlG [.nt (mkNT .nConstructorName)] := by
        intro hCN
        exact firstSets_nV_nConstructorName tk ⟨hCN, hfirst⟩
      exact finishNotCN tk l rest hpfx hnotCN
    · obtain ⟨cptTree, zsB, rfl, hheadC, hmapB⟩ := children_cons hprodB
      have hzsB : zsB = [] := children_nil hmapB
      subst hzsB
      have hvalidC : validLptree cmlG cptTree := hchildrenB cptTree (by simp)
      have hfrC : realFringe cptTree = pfx.map CompleteTK := by
        simpa using hfrflatB
      have hrelC : parsingRel cptTree
          (mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) [cptTree]]) := by
        apply parsingRel_of_fringe_eq
        · simp [realFringe_mkNd]
        · rw [hheadC]
          have hpar : treeHead (mkNd (mkNT .nPapp)
              [mkNd (mkNT .nPbase) [cptTree]]) = .nt (mkNT .nPapp) :=
            treeHead_mkNd _ _
          rw [hpar]
          simp [parsingHeadRank, ntRank]
      obtain ⟨eoC, hCRaw⟩ := complete_child_auto
        (mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) [cptTree]])
        cptTree ih hrelC .nConstructorName (by complete_dom) pfx sfx
        hvalidC (by simpa using hheadC) (fun _ => by simp [stoppers]) hfrC
      have hConPnt : PegEval cmlPEG (pfx ++ sfx, pnt .nConstructorName)
          (.success sfx [cptTree] eoC) := by
        simpa [pnt] using hCRaw
      obtain ⟨flP, feP, hfailP⟩ := nPbase_failure_of_notin (i := sfx)
        hstopNotin
      have hlistNil : PegEvalList cmlPEG (sfx, .nt (mkNT .nPbase) id)
          (sfx, [], (flP, feP)) := by
        refine PegEvalList.listNil (.nt (mkNT .nPbase) id) sfx flP feP ?_
        simpa [pnt] using hfailP
      have hRpt : PegEval cmlPEG (sfx, .rpt (pnt .nPbase) List.flatten)
          (.success sfx [] (some (flP, feP))) := by
        have hlistP : PegEvalList cmlPEG (sfx, pnt .nPbase)
            (sfx, [], (flP, feP)) := by
          simpa [pnt] using hlistNil
        exact peg_rpt_success_of_list cmlPEG (pnt .nPbase)
          List.flatten hlistP
      have hRptSeq := peg_seql_single_success cmlPEG
        (.rpt (pnt .nPbase) List.flatten) id hRpt
      have hAll := peg_seql_cons_success cmlPEG (pnt .nConstructorName)
        [.rpt (pnt .nPbase) List.flatten] nPappAction hConPnt hRptSeq
      have hact : nPappAction [cptTree] =
          [mkNd (mkNT .nPapp) [mkNd (mkNT .nPbase) [cptTree]]] := by
        simp [nPappAction, bindNT, bindNT0, mkNd, mkNT]
      have hFirstAlt : PegEval cmlPEG (pfx ++ sfx, nPappFirstAlt)
          (.success sfx [mkNd (mkNT .nPapp)
            [mkNd (mkNT .nPbase) [cptTree]]] none) := by
        rw [nPappFirstAlt_eq]
        simpa [hact] using hAll
      obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG nPappFirstAlt
        [pegfCml (pnt .nPbase) (bindNT .nPapp)] hFirstAlt
      refine ⟨eo', ?_⟩
      apply peg_nt_of_rule hlook
      exact hChoice
    · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprodB hfrflatB
      exact finishNotCN (.intT i) l [] (by simpa using hpfx)
        (by simp [firstSet_nConstructorName])
    · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprodB hfrflatB
      exact finishNotCN (.stringT m) l [] (by simpa using hpfx)
        (by simp [firstSet_nConstructorName])
    · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprodB hfrflatB
      exact finishNotCN (.charT c) l [] (by simpa using hpfx)
        (by simp [firstSet_nConstructorName])
    · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
        (N := .nPbase) (X := .nPtuple) hvalidB hfringeB hprodB
        not_nullable_Ptuple
      have htk : tk = .lparT := by
        rw [firstSet_nPtuple] at hfirst
        simpa using hfirst
      subst htk
      exact finishNotCN .lparT l rest hpfx
        (by simp [firstSet_nConstructorName])
    · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hprodB hfrflatB
      exact finishNotCN .underbarT l [] (by simpa using hpfx)
        (by simp [firstSet_nConstructorName])
    · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPbase)
        hvalidB hfringeB (by simpa using hprodB)
      exact finishNotCN .lbrackT l rest hpfx
        (by simp [firstSet_nConstructorName])
    · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPbase)
        hvalidB hfringeB (by simpa using hprodB)
      exact finishNotCN .lbrackT l rest hpfx
        (by simp [firstSet_nConstructorName])
    · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPbase)
        hvalidB hfringeB (by simpa using hprodB)
      exact finishNotCN .opT l rest hpfx
        (by simp [firstSet_nConstructorName])

end Flapjack.CakeParser
