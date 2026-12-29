module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes

@[expose] public section

/-! Completeness cases for the expression rules of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem thenT_mem_stoppers_nE :
    (.thenT : Token) ∈ stoppers .nE := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem elseT_mem_stoppers_nE :
    (.elseT : Token) ∈ stoppers .nE := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem ofT_mem_stoppers_nE :
    (.ofT : Token) ∈ stoppers .nE := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem darrowT_mem_stoppers_nPattern :
    (.darrowT : Token) ∈ stoppers .nPattern := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName,
    Grammar.validPrefixSym]

private theorem nE_head_notin_Ehandle {tk : Token}
    (h : tk = .ifT ∨ tk = .caseT ∨ tk = .fnT ∨ tk = .raiseT) :
    tk ∉ firstSet cmlG [.nt (mkNT .nEhandle)] := by
  rcases h with rfl | rfl | rfl | rfl
  all_goals
    simp [firstSet_nEhandle, firstSet_nEbase,
      firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
      firstSet_nConstructorName, Grammar.validPrefixSym]

theorem complete_nE (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nE) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nE) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nE)
    (hfringe : realFringe (mkNd (mkNT .nE) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nE) id)
      (.success sfx [mkNd (mkNT .nE) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_E
  have hprod :
      subs.map treeHead =
        [.tok .ifT, .nt (mkNT .nE), .tok .thenT, .nt (mkNT .nE),
          .tok .elseT, .nt (mkNT .nE)] ∨
      subs.map treeHead =
        [.tok .caseT, .nt (mkNT .nE), .tok .ofT, .nt (mkNT .nPEs)] ∨
      subs.map treeHead =
        [.tok .fnT, .nt (mkNT .nPattern), .tok .darrowT,
          .nt (mkNT .nE)] ∨
      subs.map treeHead = [.tok .raiseT, .nt (mkNT .nE)] ∨
      subs.map treeHead = [.nt (mkNT .nEhandle)] := by
    simpa using hprodF
  let alt1 : CmlRule := seqlCml [tokeq .raiseT, pnt .nE] (bindNT .nE)
  let alt2 : CmlRule := pegfCml (pnt .nEhandle) (bindNT .nE)
  let alt3 : CmlRule :=
    seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE,
      tokeq .elseT, pnt .nE] (bindNT .nE)
  let alt4 : CmlRule :=
    seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE]
      (bindNT .nE)
  let alt5 : CmlRule :=
    seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs]
      (bindNT .nE)
  let alts : List CmlRule := [alt1, alt2, alt3, alt4, alt5]
  have hruleF : holFapply cmlPEG.rules (mkNT .nE) = choicelCml alts := by
    simpa [alts, alt1, alt2, alt3, alt4, alt5] using
      (holFapply_of_lookup cmlPEG_rules_nE)
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  have hdomEhandle : mkNT .nEhandle ∈ cmlPEG.rules.dom := by
    rw [FDOM_cmlPEG]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    simp
  have hmemEhandle : (.nt (mkNT .nEhandle) id) ∈ Gexprs cmlPEG := by
    refine mem_Gexprs_of_lookup_subexprs (N := .nE)
      (rule := choicelCml alts) hlook ?_
    simp [alts, alt1, alt2, alt3, alt4, alt5, subexprs, choicelCml,
      seqlCml, pegfCml, pnt]
  rcases hprod with hprod | hprod | hprod | hprod | hprod
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nE)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_tok_nt_alt (N := .nE)
      (N1 := .nE) (N2 := .nE) (N3 := .nE)
      (tok1 := .ifT) (tok2 := .thenT) (tok3 := .elseT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hdom3 := by complete_dom)
      (hstopTok2 := thenT_mem_stoppers_nE)
      (hstopTok3 := elseT_mem_stoppers_nE)
      (hsubN3 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1, alt2] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · dsimp [alt1]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .raiseT) (tk := .ifT)
            (l := l) (i := rest ++ sfx) [pnt .nE] (bindNT .nE)
            (by simp)⟩
      · dsimp [alt2]
        rw [hpfx, List.cons_append]
        obtain ⟨fl, fe, hf⟩ := pegf_pnt_fail_of_notin
          (N := .nEhandle) (tk := .ifT) (l := l) (rest := rest ++ sfx)
          (f := bindNT .nE)
          (nE_head_notin_Ehandle (Or.inl rfl))
          notPeg0_nEhandle hmemEhandle
        exact ⟨fl, fe, hf⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [alt4, alt5] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nE)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nE)
      (N1 := .nE) (N2 := .nPEs) (tok1 := .caseT) (tok2 := .ofT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := ofT_mem_stoppers_nE)
      (hsubN2 := by
        intro t ht
        simpa [stoppers] using ht)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1, alt2, alt3, alt4] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      · dsimp [alt1]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .raiseT) (tk := .caseT)
            (l := l) (i := rest ++ sfx) [pnt .nE] (bindNT .nE)
            (by simp)⟩
      · dsimp [alt2]
        rw [hpfx, List.cons_append]
        obtain ⟨fl, fe, hf⟩ := pegf_pnt_fail_of_notin
          (N := .nEhandle) (tk := .caseT) (l := l) (rest := rest ++ sfx)
          (f := bindNT .nE)
          (nE_head_notin_Ehandle (Or.inr (Or.inl rfl)))
          notPeg0_nEhandle hmemEhandle
        exact ⟨fl, fe, hf⟩
      · dsimp [alt3]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .ifT) (tk := .caseT)
            (l := l) (i := rest ++ sfx)
            [pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nE]
            (bindNT .nE) (by simp)⟩
      · dsimp [alt4]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .fnT) (tk := .caseT)
            (l := l) (i := rest ++ sfx)
            [pnt .nPattern, tokeq .darrowT, pnt .nE]
            (bindNT .nE) (by simp)⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3, alt4] alt5 [] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nE)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nE)
      (N1 := .nPattern) (N2 := .nE) (tok1 := .fnT) (tok2 := .darrowT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := darrowT_mem_stoppers_nPattern)
      (hsubN2 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1, alt2, alt3] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · dsimp [alt1]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .raiseT) (tk := .fnT)
            (l := l) (i := rest ++ sfx) [pnt .nE] (bindNT .nE)
            (by simp)⟩
      · dsimp [alt2]
        rw [hpfx, List.cons_append]
        obtain ⟨fl, fe, hf⟩ := pegf_pnt_fail_of_notin
          (N := .nEhandle) (tk := .fnT) (l := l) (rest := rest ++ sfx)
          (f := bindNT .nE)
          (nE_head_notin_Ehandle (Or.inr (Or.inr (Or.inl rfl))))
          notPeg0_nEhandle hmemEhandle
        exact ⟨fl, fe, hf⟩
      · dsimp [alt3]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .ifT) (tk := .fnT)
            (l := l) (i := rest ++ sfx)
            [pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nE]
            (bindNT .nE) (by simp)⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3] alt4 [alt5] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nE)
      (N1 := .nE) (tok1 := .raiseT)
      (hdom1 := by complete_dom) (hsubN1 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG alt1
      [alt2, alt3, alt4, alt5] hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nE) (X := .nEhandle) hvalid hfringe
      (by simpa using hprod) not_nullable_Ehandle
    have hneRaise : tk ≠ .raiseT := by
      intro heq
      subst heq
      exact nE_head_notin_Ehandle (Or.inr (Or.inr (Or.inr rfl))) hfirst
    obtain ⟨eo, hAlt⟩ := eval_pegf_pnt_alt (N := .nE)
      (N1 := .nEhandle) (hdom1 := hdomEhandle)
      (hsubN1 := subset_rfl)
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact ⟨l, cmlPEG.tokFalse,
        peg_seql_tok_fail_of_ne (t := .raiseT) (tk := tk)
          (l := l) (i := rest ++ sfx) [pnt .nE] (bindNT .nE) hneRaise⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3, alt4, alt5] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice

private theorem nPE_ElogicOR_head_not_literals {tk : Token}
    (h : tk ∈ firstSet cmlG [.nt (mkNT .nElogicOR)]) :
    tk ≠ .ifT ∧ tk ≠ .caseT ∧ tk ≠ .fnT ∧ tk ≠ .raiseT := by
  rw [firstSet_nElogicOR (rest := []), firstSet_nEbase, firstSet_nFQV,
    firstSet_nV, firstSet_nEliteral, firstSet_nConstructorName] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals
    intro heq
    subst heq
    simp [Grammar.validPrefixSym] at h

private theorem stoppers_nPE_subset_nElogicOR :
    stoppers .nPE ⊆ stoppers .nElogicOR := by
  operator_side

private theorem barT_mem_stoppers_nElogicOR :
    (.barT : Token) ∈ stoppers .nElogicOR := by
  simp [stoppers, firstSet_nMultOps, firstSet_nRelOps, firstSet_nListOps,
    firstSet_nAddOps, firstSet_nCompOps, firstSet_nEbase,
    firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem handleT_mem_stoppers_nElogicOR :
    (.handleT : Token) ∈ stoppers .nElogicOR := by
  simp [stoppers, firstSet_nMultOps, firstSet_nRelOps, firstSet_nListOps,
    firstSet_nAddOps, firstSet_nCompOps, firstSet_nEbase,
    firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

theorem complete_nPE (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nPE) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nPE) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPE)
    (hfringe : realFringe (mkNd (mkNT .nPE) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nPE) id)
      (.success sfx [mkNd (mkNT .nPE) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_PE
  have hprod :
      subs.map treeHead =
        [.tok .caseT, .nt (mkNT .nE), .tok .ofT, .nt (mkNT .nPEs)] ∨
      subs.map treeHead =
        [.tok .ifT, .nt (mkNT .nE), .tok .thenT, .nt (mkNT .nE),
          .tok .elseT, .nt (mkNT .nPE)] ∨
      subs.map treeHead =
        [.tok .fnT, .nt (mkNT .nPattern), .tok .darrowT, .nt (mkNT .nE)] ∨
      subs.map treeHead = [.tok .raiseT, .nt (mkNT .nPE)] ∨
      subs.map treeHead =
        [.nt (mkNT .nElogicOR), .nt (mkNT .nPEsfx)] := by
    simpa using hprodF
  let alt1 : CmlRule :=
    seqlCml [tokeq .ifT, pnt .nE, tokeq .thenT, pnt .nE,
      tokeq .elseT, pnt .nPE] (bindNT .nPE)
  let alt2 : CmlRule :=
    seqlCml [tokeq .caseT, pnt .nE, tokeq .ofT, pnt .nPEs]
      (bindNT .nPE)
  let alt3 : CmlRule :=
    seqlCml [tokeq .fnT, pnt .nPattern, tokeq .darrowT, pnt .nE]
      (bindNT .nPE)
  let alt4 : CmlRule := seqlCml [tokeq .raiseT, pnt .nPE] (bindNT .nPE)
  let alt5 : CmlRule :=
    seqlCml [pnt .nElogicOR, pnt .nPEsfx] (bindNT .nPE)
  let alts : List CmlRule := [alt1, alt2, alt3, alt4, alt5]
  have hruleF : holFapply cmlPEG.rules (mkNT .nPE) = choicelCml alts := by
    simpa [alts, alt1, alt2, alt3, alt4, alt5] using
      (holFapply_of_lookup cmlPEG_rules_nPE)
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod | hprod | hprod | hprod
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPE)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nPE)
      (N1 := .nE) (N2 := .nPEs) (tok1 := .caseT) (tok2 := .ofT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := ofT_mem_stoppers_nE) (hsubN2 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact ⟨l, cmlPEG.tokFalse,
        peg_seql_tok_fail_of_ne (t := .ifT) (tk := .caseT)
          (l := l) (i := rest ++ sfx)
          [pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
          (bindNT .nPE) (by simp)⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3, alt4, alt5] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_tok_nt_alt (N := .nPE)
      (N1 := .nE) (N2 := .nE) (N3 := .nPE)
      (tok1 := .ifT) (tok2 := .thenT) (tok3 := .elseT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hdom3 := by complete_dom)
      (hstopTok2 := thenT_mem_stoppers_nE)
      (hstopTok3 := elseT_mem_stoppers_nE)
      (hsubN3 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG alt1
      [alt2, alt3, alt4, alt5] hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPE)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nPE)
      (N1 := .nPattern) (N2 := .nE) (tok1 := .fnT) (tok2 := .darrowT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := darrowT_mem_stoppers_nPattern)
      (hsubN2 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1, alt2] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · dsimp [alt1]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .ifT) (tk := .fnT)
            (l := l) (i := rest ++ sfx)
            [pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
            (bindNT .nPE) (by simp)⟩
      · dsimp [alt2]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .caseT) (tk := .fnT)
            (l := l) (i := rest ++ sfx)
            [pnt .nE, tokeq .ofT, pnt .nPEs]
            (bindNT .nPE) (by simp)⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [alt4, alt5] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nPE)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nPE)
      (N1 := .nPE) (tok1 := .raiseT)
      (hdom1 := by complete_dom) (hsubN1 := subset_rfl)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hpre : ∀ b ∈ ([alt1, alt2, alt3] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · dsimp [alt1]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .ifT) (tk := .raiseT)
            (l := l) (i := rest ++ sfx)
            [pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
            (bindNT .nPE) (by simp)⟩
      · dsimp [alt2]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .caseT) (tk := .raiseT)
            (l := l) (i := rest ++ sfx)
            [pnt .nE, tokeq .ofT, pnt .nPEs]
            (bindNT .nPE) (by simp)⟩
      · dsimp [alt3]
        rw [hpfx, List.cons_append]
        exact ⟨l, cmlPEG.tokFalse,
          peg_seql_tok_fail_of_ne (t := .fnT) (tk := .raiseT)
            (l := l) (i := rest ++ sfx)
            [pnt .nPattern, tokeq .darrowT, pnt .nE]
            (bindNT .nPE) (by simp)⟩
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3] alt4 [alt5] hpre hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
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
    let parent : PT := mkNd (mkNT .nPE) [x, y]
    have hfrParentEq : realFringe parent =
        realFringe x ++ realFringe y := by
      dsimp [parent]
      simp [realFringe_mkNd]
    have hxpos : 0 < (realFringe x).length :=
      rfringe_length_not_nullable cmlG (.nt (mkNT .nElogicOR)) x
        not_nullable_ElogicOR (by simpa using hheadx) hvalidx
    have hxne : realFringe x ≠ [] := by
      intro h
      rw [h] at hxpos
      simp at hxpos
    have hrelx : parsingRel x parent := by
      by_cases hpYnil : pY = []
      · apply parsingRel_of_fringe_eq
        · rw [hfrParentEq]
          have hynil : realFringe y = [] := by
            rw [← hfry, hpYnil]
            simp
          rw [hynil, List.append_nil]
        · rw [hheadx]
          have hpar : treeHead parent = .nt (mkNT .nPE) := treeHead_mkNd _ _
          rw [hpar]
          simp [parsingHeadRank, ntRank]
      · apply parsingRel_of_extra_right (extra := realFringe y)
          hfrParentEq
        intro hnil
        apply hpYnil
        have hmap : pY.map CompleteTK = [] := by
          rw [hfry, hnil]
        exact List.map_eq_nil_iff.mp hmap
    have hrely : parsingRel y parent := by
      apply parsingRel_of_extra_left (extra := realFringe x) hfrParentEq
      exact hxne
    have hstopX : (pY ++ sfx) ≠ [] →
        (holHd (pY ++ sfx)).1 ∈ stoppers .nElogicOR := by
      intro hne
      cases pY with
      | nil =>
        have hneS : sfx ≠ [] := by simpa using hne
        exact stoppers_nPE_subset_nElogicOR (hstop hneS)
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hfrY : realFringe y =
            (Symbol.tok tk, l) :: tl.map CompleteTK := by
          rw [← hfry]
          simp [CompleteTK]
        have hmem := rfirstSet_nonempty_fringe y tk l (tl.map CompleteTK)
          cmlG ⟨hfrY, hvalidy⟩
        rw [hheady, firstSet_nPEsfx (rest := [])] at hmem
        simp only [Set.mem_union, Set.mem_singleton_iff, firstSet_NIL,
          Set.mem_empty_iff_false, or_false] at hmem
        have hhead : (holHd (((tk, l) :: tl) ++ sfx)).1 = tk := by
          simp [holHd]
        rw [hhead]
        rcases hmem with hbar | hhandle
        · subst hbar
          exact barT_mem_stoppers_nElogicOR
        · subst hhandle
          exact handleT_mem_stoppers_nElogicOR
    have hstopY : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPEsfx := by
      intro hne
      simpa [stoppers] using hstop hne
    obtain ⟨eoX, hxRaw⟩ := complete_child_auto parent x ih hrelx
      .nElogicOR (by complete_dom) pX (pY ++ sfx) hvalidx
      (by simpa using hheadx) hstopX hfrx.symm
    obtain ⟨eoY, hyRaw⟩ := complete_child_auto parent y ih hrely
      .nPEsfx (by complete_dom) pY sfx hvalidy
      (by simpa using hheady) hstopY hfry.symm
    have hxEval : PegEval cmlPEG (pX ++ (pY ++ sfx), pnt .nElogicOR)
        (.success (pY ++ sfx) [x] eoX) := by
      simpa [pnt] using hxRaw
    have hyEval : PegEval cmlPEG (pY ++ sfx, pnt .nPEsfx)
        (.success sfx [y] eoY) := by
      simpa [pnt] using hyRaw
    have hySeq := peg_seql_single_success cmlPEG (pnt .nPEsfx) id hyEval
    have hAll := peg_seql_cons_success cmlPEG (pnt .nElogicOR)
      [pnt .nPEsfx] (bindNT .nPE) hxEval hySeq
    have hxpos' : 0 < pX.length := by
      have h := hxpos
      rw [← hfrx, List.length_map] at h
      exact h
    have hpre : ∀ b ∈ ([alt1, alt2, alt3, alt4] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      cases pX with
      | nil => simp at hxpos'
      | cons hd tl =>
        obtain ⟨tk, l⟩ := hd
        have hfrCons : realFringe x =
            (Symbol.tok tk, l) :: tl.map CompleteTK := by
          rw [← hfrx]
          simp [CompleteTK]
        have hfirst : tk ∈ firstSet cmlG [.nt (mkNT .nElogicOR)] := by
          have h := rfirstSet_nonempty_fringe x tk l (tl.map CompleteTK)
            cmlG ⟨hfrCons, hvalidx⟩
          rwa [hheadx] at h
        obtain ⟨hneIf, hneCase, hneFn, hneRaise⟩ :=
          nPE_ElogicOR_head_not_literals hfirst
        have hpfx2 : pfx = (tk, l) :: (tl ++ pY) := by
          rw [hpfx]
          simp [List.cons_append]
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · dsimp [alt1]
          rw [hpfx2, List.cons_append]
          exact ⟨l, cmlPEG.tokFalse,
            peg_seql_tok_fail_of_ne (t := .ifT) (tk := tk)
              (l := l) (i := (tl ++ pY) ++ sfx)
              [pnt .nE, tokeq .thenT, pnt .nE, tokeq .elseT, pnt .nPE]
              (bindNT .nPE) hneIf⟩
        · dsimp [alt2]
          rw [hpfx2, List.cons_append]
          exact ⟨l, cmlPEG.tokFalse,
            peg_seql_tok_fail_of_ne (t := .caseT) (tk := tk)
              (l := l) (i := (tl ++ pY) ++ sfx)
              [pnt .nE, tokeq .ofT, pnt .nPEs]
              (bindNT .nPE) hneCase⟩
        · dsimp [alt3]
          rw [hpfx2, List.cons_append]
          exact ⟨l, cmlPEG.tokFalse,
            peg_seql_tok_fail_of_ne (t := .fnT) (tk := tk)
              (l := l) (i := (tl ++ pY) ++ sfx)
              [pnt .nPattern, tokeq .darrowT, pnt .nE]
              (bindNT .nPE) hneFn⟩
        · dsimp [alt4]
          rw [hpfx2, List.cons_append]
          exact ⟨l, cmlPEG.tokFalse,
            peg_seql_tok_fail_of_ne (t := .raiseT) (tk := tk)
              (l := l) (i := (tl ++ pY) ++ sfx)
              [pnt .nPE] (bindNT .nPE) hneRaise⟩
    have hAlt5 : PegEval cmlPEG (pfx ++ sfx, alt5)
        (.success sfx [mkNd (mkNT .nPE) [x, y]] none) := by
      dsimp [alt5]
      have hinput : pfx ++ sfx = pX ++ (pY ++ sfx) := by
        rw [hpfx, List.append_assoc]
      rw [hinput]
      simpa [bindNT, bindNT0, mkNd, mkNT, List.append_assoc] using hAll
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3, alt4] alt5 [] hpre hAlt5
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice

end Flapjack.CakeParser
