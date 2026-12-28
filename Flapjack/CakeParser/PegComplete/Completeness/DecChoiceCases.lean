module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes

@[expose] public section

/-! Completeness cases for the declaration-choice rules of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem stoppers_nSpecLine_subset_nType :
    stoppers .nSpecLine ⊆ stoppers .nType := by
  operator_side

private theorem stoppers_nSpecLine_subset_nOptTypEqn :
    stoppers .nSpecLine ⊆ stoppers .nOptTypEqn := by
  operator_side

private theorem stoppers_nSpecLine_subset_nDconstructor :
    stoppers .nSpecLine ⊆ stoppers .nDconstructor := by
  operator_side

private theorem stoppers_nSpecLine_subset_nTypeDec :
    stoppers .nSpecLine ⊆ stoppers .nTypeDec := by
  operator_side

private theorem stoppers_nLetDec_subset_nE :
    stoppers .nLetDec ⊆ stoppers .nE := by
  intro t ht
  simp [stoppers] at ht ⊢
  exact ht.1

private theorem stoppers_nLetDec_subset_nAndFDecls :
    stoppers .nLetDec ⊆ stoppers .nAndFDecls := by
  intro t ht
  simp [stoppers] at ht ⊢
  exact ht

theorem complete_nSpecLine (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nSpecLine) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nSpecLine) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nSpecLine)
    (hfringe : realFringe (mkNd (mkNT .nSpecLine) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nSpecLine) id)
      (.success sfx [mkNd (mkNT .nSpecLine) subs] eo) := by
  obtain ⟨hprodF, -, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_SpecLine
  have hprod : subs.map treeHead =
      [.tok .valT, .nt (mkNT .nV), .tok .colonT, .nt (mkNT .nType)] ∨
      subs.map treeHead =
        [.tok .typeT, .nt (mkNT .nTypeName), .nt (mkNT .nOptTypEqn)] ∨
      subs.map treeHead =
        [.tok .exceptionT, .nt (mkNT .nDconstructor)] ∨
      subs.map treeHead = [.nt (mkNT .nTypeDec)] := by
    simpa using hprodF
  let alt1 : CmlRule :=
    seqlCml [tokeq .valT, pnt .nV, tokeq .colonT, pnt .nType]
      (bindNT .nSpecLine)
  let alt2 : CmlRule :=
    seqlCml [tokeq .typeT, pnt .nTypeName, pnt .nOptTypEqn]
      (bindNT .nSpecLine)
  let alt3 : CmlRule :=
    seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nSpecLine)
  let alt4 : CmlRule := pegfCml (pnt .nTypeDec) (bindNT .nSpecLine)
  let alts : List CmlRule := [alt1, alt2, alt3, alt4]
  have hruleF : holFapply cmlPEG.rules (mkNT .nSpecLine) =
      choicelCml alts := by
    simpa [alts, alt1, alt2, alt3, alt4] using
      (holFapply_of_lookup cmlPEG_rules_nSpecLine)
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod | hprod | hprod
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nSpecLine)
      (N1 := .nV) (N2 := .nType) (tok1 := .valT) (tok2 := .colonT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := by simp [stoppers])
      (hsubN2 := stoppers_nSpecLine_subset_nType)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG alt1
      [alt2, alt3, alt4] hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nSpecLine)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_nt_alt (N := .nSpecLine)
      (N1 := .nTypeName) (N2 := .nOptTypEqn) (tok1 := .typeT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hsubN1 := by intro t _; simp [stoppers])
      (hsubN2 := stoppers_nSpecLine_subset_nOptTypEqn)
      (hstopN1First := by intro _ _; simp [stoppers])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .typeT)
        (l := l) (i := rest ++ sfx) [pnt .nV, tokeq .colonT, pnt .nType]
        (bindNT .nSpecLine) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3, alt4] (by
        intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nSpecLine)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nSpecLine)
      (N1 := .nDconstructor) (tok1 := .exceptionT)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nSpecLine_subset_nDconstructor)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .exceptionT)
        (l := l) (i := rest ++ sfx) [pnt .nV, tokeq .colonT, pnt .nType]
        (bindNT .nSpecLine) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .typeT) (tk := .exceptionT)
        (l := l) (i := rest ++ sfx) [pnt .nTypeName, pnt .nOptTypEqn]
        (bindNT .nSpecLine) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [alt4] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nSpecLine) (X := .nTypeDec) hvalid hfringe
      (by simpa using hprod) not_nullable_TypeDec
    have htk : tk = .datatypeT := by
      rw [firstSet_nTypeDec] at hfirst
      simpa using hfirst
    subst htk
    obtain ⟨eo, hAlt⟩ := eval_pegf_pnt_alt (N := .nSpecLine)
      (N1 := .nTypeDec)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nSpecLine_subset_nTypeDec)
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx) [pnt .nV, tokeq .colonT, pnt .nType]
        (bindNT .nSpecLine) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .typeT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx) [pnt .nTypeName, pnt .nOptTypEqn]
        (bindNT .nSpecLine) (by simp)
    have hAlt3Fail : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt3]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .exceptionT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx) [pnt .nDconstructor]
        (bindNT .nSpecLine) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3] alt4 [] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt3Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice

theorem complete_nLetDec (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nLetDec) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nLetDec) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nLetDec)
    (hfringe : realFringe (mkNd (mkNT .nLetDec) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nLetDec) id)
      (.success sfx [mkNd (mkNT .nLetDec) subs] eo) := by
  obtain ⟨hprodF, -, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_LetDec
  have hprod : subs.map treeHead =
      [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT, .nt (mkNT .nE)] ∨
      subs.map treeHead = [.tok .funT, .nt (mkNT .nAndFDecls)] := by
    simpa using hprodF
  let alt1 : CmlRule :=
    seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE]
      (bindNT .nLetDec)
  let alt2 : CmlRule :=
    seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nLetDec)
  have hruleF : holFapply cmlPEG.rules (mkNT .nLetDec) =
      choicelCml [alt1, alt2] := by
    simpa [alt1, alt2] using (holFapply_of_lookup cmlPEG_rules_nLetDec)
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  rcases hprod with hprod | hprod
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nLetDec)
      (N1 := .nPattern) (N2 := .nE) (tok1 := .valT) (tok2 := .equalsT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := by
        simp [stoppers, firstSet_nV, firstSet_nConstructorName])
      (hsubN2 := stoppers_nLetDec_subset_nE)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG alt1 [alt2] hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alt1, alt2, List.cons_append, List.nil_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nLetDec)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nLetDec)
      (N1 := .nAndFDecls) (tok1 := .funT)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nLetDec_subset_nAndFDecls)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .funT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nLetDec) (by simp)
    obtain ⟨eo', hChoice⟩ := choicel_succ_second cmlPEG alt1 alt2
      ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩ hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [hpfx] using hChoice

private theorem stoppers_nDecl_subset_nE :
    stoppers .nDecl ⊆ stoppers .nE := by
  intro t ht
  simp [stoppers] at ht ⊢
  exact ht.1

private theorem stoppers_nDecl_subset_nAndFDecls :
    stoppers .nDecl ⊆ stoppers .nAndFDecls := by
  operator_side

private theorem stoppers_nDecl_subset_nDconstructor :
    stoppers .nDecl ⊆ stoppers .nDconstructor := by
  operator_side

private theorem stoppers_nDecl_subset_nTypeDec :
    stoppers .nDecl ⊆ stoppers .nTypeDec := by
  operator_side

private theorem stoppers_nDecl_subset_nTypeAbbrevDec :
    stoppers .nDecl ⊆ stoppers .nTypeAbbrevDec := by
  operator_side

private theorem stoppers_nDecl_subset_nStructure :
    stoppers .nDecl ⊆ stoppers .nStructure := by
  intro t ht
  simp [stoppers]

private theorem mem_Gexprs_of_lookup_subexprs {N X : Nonterminal}
    {rule : CmlRule}
    (hlook : cmlPEG.rules.lookup (mkNT N) = some rule)
    (hsub : (.nt (mkNT X) id) ∈ subexprs rule) :
    (.nt (mkNT X) id) ∈ Gexprs cmlPEG := by
  have hrule : rule ∈ holFrange cmlPEG.rules :=
    (inFrangeFlookup cmlPEG.rules rule).mpr ⟨mkNT N, hlook⟩
  rw [Gexprs]
  exact Set.mem_sUnion.2
    ⟨subexprs rule, Set.mem_image_of_mem subexprs
      (Set.mem_insert_of_mem _ hrule), hsub⟩

private theorem mem_Gexprs_nTypeDec :
    (.nt (mkNT .nTypeDec) id) ∈ Gexprs cmlPEG := by
  let rule : CmlRule := choicelCml [
    seqlCml [tokeq .valT, pnt .nV, tokeq .colonT, pnt .nType]
      (bindNT .nSpecLine),
    seqlCml [tokeq .typeT, pnt .nTypeName, pnt .nOptTypEqn]
      (bindNT .nSpecLine),
    seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nSpecLine),
    pegfCml (pnt .nTypeDec) (bindNT .nSpecLine)]
  have hlook : cmlPEG.rules.lookup (mkNT .nSpecLine) = some rule := by
    simpa [rule] using cmlPEG_rules_nSpecLine
  refine mem_Gexprs_of_lookup_subexprs hlook ?_
  simp [rule, subexprs, choicelCml, seqlCml, pegfCml, pnt]

private theorem mem_Gexprs_nTypeAbbrevDec :
    (.nt (mkNT .nTypeAbbrevDec) id) ∈ Gexprs cmlPEG := by
  let rule : CmlRule := choicelCml [
    seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE]
      (bindNT .nDecl),
    seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nDecl),
    seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nDecl),
    seqlCml [tokeq .localT, pnt .nDecls, tokeq .inT, pnt .nDecls,
      tokeq .endT] (bindNT .nDecl),
    seqlCml [pnt .nTypeDec] (bindNT .nDecl),
    seqlCml [pnt .nTypeAbbrevDec] (bindNT .nDecl),
    seqlCml [pnt .nStructure] (bindNT .nDecl)]
  have hlook : cmlPEG.rules.lookup (mkNT .nDecl) = some rule := by
    simpa [rule] using cmlPEG_rules_nDecl
  refine mem_Gexprs_of_lookup_subexprs hlook ?_
  simp [rule, subexprs, choicelCml, seqlCml, pegfCml, pnt]

private theorem inT_mem_stoppers_nDecls :
    (.inT : Token) ∈ stoppers .nDecls := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem endT_mem_stoppers_nDecls :
    (.endT : Token) ∈ stoppers .nDecls := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

theorem complete_nDecl (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nDecl) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nDecl) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDecl)
    (hfringe : realFringe (mkNd (mkNT .nDecl) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDecl) id)
      (.success sfx [mkNd (mkNT .nDecl) subs] eo) := by
  obtain ⟨hprodF, -, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Decl
  have hprod : subs.map treeHead =
      [.tok .valT, .nt (mkNT .nPattern), .tok .equalsT, .nt (mkNT .nE)] ∨
      subs.map treeHead = [.tok .funT, .nt (mkNT .nAndFDecls)] ∨
      subs.map treeHead = [.nt (mkNT .nTypeDec)] ∨
      subs.map treeHead =
        [.tok .exceptionT, .nt (mkNT .nDconstructor)] ∨
      subs.map treeHead = [.nt (mkNT .nTypeAbbrevDec)] ∨
      subs.map treeHead =
        [.tok .localT, .nt (mkNT .nDecls), .tok .inT, .nt (mkNT .nDecls),
          .tok .endT] ∨
      subs.map treeHead = [.nt (mkNT .nStructure)] := by
    simpa using hprodF
  let alt1 : CmlRule :=
    seqlCml [tokeq .valT, pnt .nPattern, tokeq .equalsT, pnt .nE]
      (bindNT .nDecl)
  let alt2 : CmlRule :=
    seqlCml [tokeq .funT, pnt .nAndFDecls] (bindNT .nDecl)
  let alt3 : CmlRule :=
    seqlCml [tokeq .exceptionT, pnt .nDconstructor] (bindNT .nDecl)
  let alt4 : CmlRule :=
    seqlCml [tokeq .localT, pnt .nDecls, tokeq .inT, pnt .nDecls,
      tokeq .endT] (bindNT .nDecl)
  let alt5 : CmlRule := seqlCml [pnt .nTypeDec] (bindNT .nDecl)
  let alt6 : CmlRule := seqlCml [pnt .nTypeAbbrevDec] (bindNT .nDecl)
  let alt7 : CmlRule := seqlCml [pnt .nStructure] (bindNT .nDecl)
  let alts : List CmlRule := [alt1, alt2, alt3, alt4, alt5, alt6, alt7]
  have hruleF : holFapply cmlPEG.rules (mkNT .nDecl) = choicelCml alts := by
    simpa [alts, alt1, alt2, alt3, alt4, alt5, alt6, alt7] using
      (holFapply_of_lookup cmlPEG_rules_nDecl)
  have hlook := cmlPEG_lookup_of_holFapply (by complete_dom) hruleF
  have hmemTypeDec := mem_Gexprs_nTypeDec
  have hmemTypeAbbrevDec := mem_Gexprs_nTypeAbbrevDec
  rcases hprod with hprod | hprod | hprod | hprod | hprod | hprod | hprod
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_alt (N := .nDecl)
      (N1 := .nPattern) (N2 := .nE) (tok1 := .valT) (tok2 := .equalsT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := by
        simp [stoppers, firstSet_nV, firstSet_nConstructorName])
      (hsubN2 := stoppers_nDecl_subset_nE)
      subs ih hvalid pfx sfx hstop hfringe hprod
    obtain ⟨eo', hChoice⟩ := choicel_succ_first cmlPEG alt1
      [alt2, alt3, alt4, alt5, alt6, alt7] hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nDecl)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nDecl)
      (N1 := .nAndFDecls) (tok1 := .funT)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nDecl_subset_nAndFDecls)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .funT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nDecl) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1] alt2 [alt3, alt4, alt5, alt6, alt7] (by
        intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nDecl) (X := .nTypeDec) hvalid hfringe
      (by simpa using hprod) not_nullable_TypeDec
    have htk : tk = .datatypeT := by
      rw [firstSet_nTypeDec] at hfirst
      simpa using hfirst
    subst htk
    obtain ⟨eo, hAlt⟩ := eval_seql_pnt_alt (N := .nDecl)
      (N1 := .nTypeDec)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nDecl_subset_nTypeDec)
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nDecl) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .funT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx) [pnt .nAndFDecls]
        (bindNT .nDecl) (by simp)
    have hAlt3Fail : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt3]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .exceptionT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx) [pnt .nDconstructor]
        (bindNT .nDecl) (by simp)
    have hAlt4Fail : PegEval cmlPEG (pfx ++ sfx, alt4)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt4]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .localT) (tk := .datatypeT)
        (l := l) (i := rest ++ sfx)
        [pnt .nDecls, tokeq .inT, pnt .nDecls, tokeq .endT]
        (bindNT .nDecl) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3, alt4] alt5 [alt6, alt7] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt3Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt4Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nDecl)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nDecl)
      (N1 := .nDconstructor) (tok1 := .exceptionT)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nDecl_subset_nDconstructor)
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .exceptionT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nDecl) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .funT) (tk := .exceptionT)
        (l := l) (i := rest ++ sfx) [pnt .nAndFDecls]
        (bindNT .nDecl) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2] alt3 [alt4, alt5, alt6, alt7] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nDecl) (X := .nTypeAbbrevDec) hvalid hfringe
      (by simpa using hprod) not_nullable_TypeAbbrevDec
    have htk : tk = .typeT := by
      rw [firstSet_nTypeAbbrevDec] at hfirst
      simpa using hfirst
    subst htk
    obtain ⟨eo, hAlt⟩ := eval_seql_pnt_alt (N := .nDecl)
      (N1 := .nTypeAbbrevDec)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nDecl_subset_nTypeAbbrevDec)
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .typeT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nDecl) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .funT) (tk := .typeT)
        (l := l) (i := rest ++ sfx) [pnt .nAndFDecls]
        (bindNT .nDecl) (by simp)
    have hAlt3Fail : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt3]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .exceptionT) (tk := .typeT)
        (l := l) (i := rest ++ sfx) [pnt .nDconstructor]
        (bindNT .nDecl) (by simp)
    have hAlt4Fail : PegEval cmlPEG (pfx ++ sfx, alt4)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt4]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .localT) (tk := .typeT)
        (l := l) (i := rest ++ sfx)
        [pnt .nDecls, tokeq .inT, pnt .nDecls, tokeq .endT]
        (bindNT .nDecl) (by simp)
    obtain ⟨fl5, fe5, hAlt5Fail⟩ := seql_pnt_fail_of_notin
      (N := .nTypeDec) (tk := .typeT) (l := l) (rest := rest ++ sfx)
      (tl := []) (f := bindNT .nDecl)
      (by simp [firstSet_nTypeDec]) notPeg0_nTypeDec hmemTypeDec
    have hAlt5Fail' : PegEval cmlPEG (pfx ++ sfx, alt5)
        (.failure fl5 fe5) := by
      simpa [alt5, hpfx, List.cons_append] using hAlt5Fail
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3, alt4, alt5] alt6 [alt7] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt3Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt4Fail⟩
        · exact ⟨fl5, fe5, hAlt5Fail'⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nDecl)
      hvalid hfringe (by simpa using hprod)
    obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_tok_alt (N := .nDecl)
      (N1 := .nDecls) (N2 := .nDecls) (tok1 := .localT)
      (tok2 := .inT) (tok3 := .endT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := inT_mem_stoppers_nDecls)
      (hstopTok3 := endT_mem_stoppers_nDecls)
      subs ih hvalid pfx sfx hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .localT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nDecl) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .funT) (tk := .localT)
        (l := l) (i := rest ++ sfx) [pnt .nAndFDecls]
        (bindNT .nDecl) (by simp)
    have hAlt3Fail : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt3]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .exceptionT) (tk := .localT)
        (l := l) (i := rest ++ sfx) [pnt .nDconstructor]
        (bindNT .nDecl) (by simp)
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3] alt4 [alt5, alt6, alt7] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt3Fail⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice
  · obtain ⟨tk, l, rest, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nDecl) (X := .nStructure) hvalid hfringe
      (by simpa using hprod) not_nullable_Structure
    have htk : tk = .structureT := by
      rw [firstSet_nStructure] at hfirst
      simpa using hfirst
    subst htk
    obtain ⟨eo, hAlt⟩ := eval_seql_pnt_alt (N := .nDecl)
      (N1 := .nStructure)
      (hdom1 := by complete_dom)
      (hsubN1 := stoppers_nDecl_subset_nStructure)
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe hprod
    have hAlt1Fail : PegEval cmlPEG (pfx ++ sfx, alt1)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt1]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .valT) (tk := .structureT)
        (l := l) (i := rest ++ sfx) [pnt .nPattern, tokeq .equalsT, pnt .nE]
        (bindNT .nDecl) (by simp)
    have hAlt2Fail : PegEval cmlPEG (pfx ++ sfx, alt2)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt2]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .funT) (tk := .structureT)
        (l := l) (i := rest ++ sfx) [pnt .nAndFDecls]
        (bindNT .nDecl) (by simp)
    have hAlt3Fail : PegEval cmlPEG (pfx ++ sfx, alt3)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt3]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .exceptionT) (tk := .structureT)
        (l := l) (i := rest ++ sfx) [pnt .nDconstructor]
        (bindNT .nDecl) (by simp)
    have hAlt4Fail : PegEval cmlPEG (pfx ++ sfx, alt4)
        (.failure l cmlPEG.tokFalse) := by
      dsimp [alt4]
      rw [hpfx, List.cons_append]
      exact peg_seql_tok_fail_of_ne (t := .localT) (tk := .structureT)
        (l := l) (i := rest ++ sfx)
        [pnt .nDecls, tokeq .inT, pnt .nDecls, tokeq .endT]
        (bindNT .nDecl) (by simp)
    obtain ⟨fl5, fe5, hAlt5Fail⟩ := seql_pnt_fail_of_notin
      (N := .nTypeDec) (tk := .structureT) (l := l) (rest := rest ++ sfx)
      (tl := []) (f := bindNT .nDecl)
      (by simp [firstSet_nTypeDec]) notPeg0_nTypeDec hmemTypeDec
    have hAlt5Fail' : PegEval cmlPEG (pfx ++ sfx, alt5)
        (.failure fl5 fe5) := by
      simpa [alt5, hpfx, List.cons_append] using hAlt5Fail
    obtain ⟨fl6, fe6, hAlt6Fail⟩ := seql_pnt_fail_of_notin
      (N := .nTypeAbbrevDec) (tk := .structureT) (l := l)
      (rest := rest ++ sfx) (tl := []) (f := bindNT .nDecl)
      (by simp [firstSet_nTypeAbbrevDec])
      notPeg0_nTypeAbbrevDec hmemTypeAbbrevDec
    have hAlt6Fail' : PegEval cmlPEG (pfx ++ sfx, alt6)
        (.failure fl6 fe6) := by
      simpa [alt6, hpfx, List.cons_append] using hAlt6Fail
    obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [alt1, alt2, alt3, alt4, alt5, alt6] alt7 [] (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨l, cmlPEG.tokFalse, hAlt1Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt2Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt3Fail⟩
        · exact ⟨l, cmlPEG.tokFalse, hAlt4Fail⟩
        · exact ⟨fl5, fe5, hAlt5Fail'⟩
        · exact ⟨fl6, fe6, hAlt6Fail'⟩) hAlt
    refine ⟨eo', ?_⟩
    apply peg_nt_of_rule hlook
    simpa [alts, List.cons_append] using hChoice

end Flapjack.CakeParser
