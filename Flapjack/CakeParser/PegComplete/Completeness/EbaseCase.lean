module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.Completeness.SeqShapes

@[expose] public section

/-! Completeness case for `nEbase` of `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private noncomputable def EbaseAlt0 : CmlRule :=
  pegfCml (pnt .nEliteral) (bindNT .nEbase)

private noncomputable def EbaseAlt1 : CmlRule :=
  seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nEbase)

private noncomputable def EbaseAlt2 : CmlRule := pegEbaseParen

private noncomputable def EbaseAlt3 : CmlRule :=
  seqlCml [tokeq .lbrackT, tryCml (pnt .nElist1), tokeq .rbrackT]
    (bindNT .nEbase)

private noncomputable def EbaseAlt4 : CmlRule :=
  seqlCml [tokeq .letT, pnt .nLetDecs, tokeq .inT, pnt .nEseq,
    tokeq .endT] (bindNT .nEbase)

private noncomputable def EbaseAlt5 : CmlRule :=
  pegfCml (pnt .nFQV) (bindNT .nEbase)

private noncomputable def EbaseAlt6 : CmlRule :=
  pegfCml (pnt .nConstructorName) (bindNT .nEbase)

private noncomputable def EbaseAlt7 : CmlRule :=
  seqlCml [tokeq .opT, pnt .nOpID] (bindNT .nEbase)

private noncomputable def EbaseAlts : List CmlRule :=
  [EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3, EbaseAlt4, EbaseAlt5,
    EbaseAlt6, EbaseAlt7]

private theorem cmlPEG_rules_nEbase_rule :
    cmlPEG.rules.lookup (mkNT .nEbase) = some (choicelCml EbaseAlts) := by
  simpa [EbaseAlts, EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3,
    EbaseAlt4, EbaseAlt5, EbaseAlt6, EbaseAlt7] using
    cmlPEG_rules_nEbase

private theorem EbaseAlt0_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT .nEliteral)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt0)
      (.failure fl fe) := by
  dsimp [EbaseAlt0]
  exact pegf_pnt_fail_of_notin (f := bindNT .nEbase)
    hnot notPeg0_nEliteral (by ntsMem)

private theorem EbaseAlt5_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT .nFQV)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt5)
      (.failure fl fe) := by
  dsimp [EbaseAlt5]
  exact pegf_pnt_fail_of_notin (f := bindNT .nEbase)
    hnot notPeg0_nFQV (by ntsMem)

private theorem EbaseAlt6_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT .nConstructorName)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt6)
      (.failure fl fe) := by
  dsimp [EbaseAlt6]
  exact pegf_pnt_fail_of_notin (f := bindNT .nEbase)
    hnot notPeg0_nConstructorName (by ntsMem)

private theorem EbaseAlt2_fail_of_head_ne {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ .lparT) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt2)
      (.failure fl fe) := by
  refine ⟨l, cmlPEG.tokFalse, ?_⟩
  dsimp [EbaseAlt2]
  rw [pegEbaseParen]
  exact peg_seql_tok_fail_of_ne (t := .lparT) (tk := tk) (l := l)
    (i := rest) [pnt .nE,
      choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
    pegEbaseParenFn hne

private theorem EbaseAlt1_fail_of_head_ne {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ .lparT) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt1)
      (.failure fl fe) := by
  dsimp [EbaseAlt1]
  exact seql_tok_fail_ne (t := .lparT) (tk := tk) (l := l) (rest := rest)
    [tokeq .rparT] (bindNT .nEbase) hne

private theorem EbaseAlt3_fail_of_head_ne {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ .lbrackT) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt3)
      (.failure fl fe) := by
  dsimp [EbaseAlt3]
  exact seql_tok_fail_ne (t := .lbrackT) (tk := tk) (l := l) (rest := rest)
    [tryCml (pnt .nElist1), tokeq .rbrackT] (bindNT .nEbase) hne

private theorem EbaseAlt4_fail_of_head_ne {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ .letT) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt4)
      (.failure fl fe) := by
  dsimp [EbaseAlt4]
  exact seql_tok_fail_ne (t := .letT) (tk := tk) (l := l) (rest := rest)
    [pnt .nLetDecs, tokeq .inT, pnt .nEseq, tokeq .endT]
    (bindNT .nEbase) hne

private theorem EbaseAlt7_fail_of_head_ne {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ .opT) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, EbaseAlt7)
      (.failure fl fe) := by
  dsimp [EbaseAlt7]
  exact seql_tok_fail_ne (t := .opT) (tk := tk) (l := l) (rest := rest)
    [pnt .nOpID] (bindNT .nEbase) hne

private theorem EbaseAlt1_fail_of_second_ne {l0 : Locs}
    {rest : List (Token × Locs)}
    (hrest : ∃ tk l tl, rest = (tk, l) :: tl ∧ tk ≠ .rparT) :
    ∃ fl fe, PegEval cmlPEG ((.lparT, l0) :: rest, EbaseAlt1)
      (.failure fl fe) := by
  obtain ⟨tk, l, tl, rfl, hne⟩ := hrest
  dsimp [EbaseAlt1]
  have hlp : PegEval cmlPEG ((.lparT, l0) :: ((tk, l) :: tl), tokeq .lparT)
      (.success ((tk, l) :: tl) (mktokLf (.lparT, l0)) none) :=
    pegEval_tokeq_self cmlPEG .lparT l0 ((tk, l) :: tl)
  have hrpar : PegEval cmlPEG (((tk, l) :: tl), tokeq .rparT)
      (.failure l cmlPEG.tokFalse) :=
    pegEval_tokeq_failure_ne cmlPEG .rparT hne
  have htail := peg_seql_single_failure cmlPEG (tokeq .rparT) id hrpar
  refine ⟨l, cmlPEG.tokFalse, ?_⟩
  exact peg_seql_cons_failure_of_tail cmlPEG (tokeq .lparT)
    [tokeq .rparT] (bindNT .nEbase) hlp htail

private theorem lpar_notin_firstSet_nEliteral :
    (.lparT : Token) ∉ firstSet cmlG [.nt (mkNT .nEliteral)] := by
  simp [firstSet_nEliteral]

private theorem lbrack_notin_firstSet_nEliteral :
    (.lbrackT : Token) ∉ firstSet cmlG [.nt (mkNT .nEliteral)] := by
  simp [firstSet_nEliteral]

private theorem letT_notin_firstSet_nEliteral :
    (.letT : Token) ∉ firstSet cmlG [.nt (mkNT .nEliteral)] := by
  simp [firstSet_nEliteral]

private theorem opT_notin_firstSet_nEliteral :
    (.opT : Token) ∉ firstSet cmlG [.nt (mkNT .nEliteral)] := by
  simp [firstSet_nEliteral]

private theorem opT_notin_firstSet_nFQV :
    (.opT : Token) ∉ firstSet cmlG [.nt (mkNT .nFQV)] := by
  simp [firstSet_nFQV, firstSet_nV, Grammar.validPrefixSym]

private theorem opT_notin_firstSet_nConstructorName :
    (.opT : Token) ∉ firstSet cmlG [.nt (mkNT .nConstructorName)] := by
  simp [firstSet_nConstructorName]

private theorem nFQV_head_facts {tk : Token}
    (h : tk ∈ firstSet cmlG [.nt (mkNT .nFQV)]) :
    tk ∉ firstSet cmlG [.nt (mkNT .nEliteral)] ∧
    tk ≠ .lparT ∧ tk ≠ .lbrackT ∧ tk ≠ .letT := by
  rw [firstSet_nFQV, firstSet_nV] at h
  simp only [Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with (⟨s, -, -, -, -, -, -, htk⟩ | ⟨s, htk, -⟩) |
    ⟨str, s, -, -, htk⟩
  · subst htk
    simp [firstSet_nEliteral]
  · subst htk
    simp [firstSet_nEliteral]
  · subst htk
    simp [firstSet_nEliteral]

private theorem nConstructorName_head_facts {tk : Token}
    (h : tk ∈ firstSet cmlG [.nt (mkNT .nConstructorName)]) :
    tk ∉ firstSet cmlG [.nt (mkNT .nEliteral)] ∧
    tk ≠ .lparT ∧ tk ≠ .lbrackT ∧ tk ≠ .letT ∧
    tk ∉ firstSet cmlG [.nt (mkNT .nFQV)] := by
  rw [firstSet_nConstructorName] at h
  simp only [Set.mem_union, Set.mem_ofPred_eq] at h
  rcases h with ⟨str, s, -, halpha, hup, htk⟩ | ⟨s, -, hup, htk⟩
  · subst htk
    simp [firstSet_nEliteral, firstSet_nFQV, firstSet_nV, halpha, hup]
  · subst htk
    simp [firstSet_nEliteral, firstSet_nFQV, firstSet_nV, hup]

private theorem rpar_mem_stoppers_nE : (.rparT : Token) ∈ stoppers .nE := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem semicolon_mem_stoppers_nE :
    (.semicolonT : Token) ∈ stoppers .nE := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem comma_mem_stoppers_nE : (.commaT : Token) ∈ stoppers .nE := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem rpar_mem_stoppers_nEseq :
    (.rparT : Token) ∈ stoppers .nEseq := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem rpar_mem_stoppers_nElist1 :
    (.rparT : Token) ∈ stoppers .nElist1 := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem rpar_notin_firstSet_nE :
    (.rparT : Token) ∉ firstSet cmlG [.nt (mkNT .nE)] :=
  (NOTIN_firstSet_nE []).2.2.2.2.2.2.1

private theorem inT_mem_stoppers_nLetDecs :
    (.inT : Token) ∈ stoppers .nLetDecs := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem endT_mem_stoppers_nEseq :
    (.endT : Token) ∈ stoppers .nEseq := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem rbrack_mem_stoppers_nElist1 :
    (.rbrackT : Token) ∈ stoppers .nElist1 := by
  simp [stoppers, nestoppers, firstSet_nMultOps, firstSet_nRelOps,
    firstSet_nListOps, firstSet_nAddOps, firstSet_nCompOps,
    firstSet_nEbase, firstSet_nFQV, firstSet_nV, firstSet_nEliteral,
    firstSet_nConstructorName, firstSet_nTyOp]

private theorem rbrack_notin_firstSet_nElist1 :
    (.rbrackT : Token) ∉ firstSet cmlG [.nt (mkNT .nElist1)] := by
  rw [firstSet_nElist1]
  exact (NOTIN_firstSet_nE []).2.2.2.2.2.2.2.1

macro "ebase_alt_fail" "(" tok:term ")" "(" l:term ")" "(" rest:term ")" : tactic =>
  `(tactic| (
    first
    | exact EbaseAlt0_fail_of_notin (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | simp [firstSet_nEliteral])
    | exact EbaseAlt1_fail_of_head_ne (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | decide | simp)
    | exact EbaseAlt2_fail_of_head_ne (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | decide | simp)
    | exact EbaseAlt3_fail_of_head_ne (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | decide | simp)
    | exact EbaseAlt4_fail_of_head_ne (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | decide | simp)
    | exact EbaseAlt5_fail_of_notin (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | simp [firstSet_nFQV, firstSet_nV,
          Grammar.validPrefixSym])
    | exact EbaseAlt6_fail_of_notin (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | simp [firstSet_nConstructorName])
    | exact EbaseAlt7_fail_of_head_ne (tk := $tok) (l := $l) (rest := $rest)
        (by first | assumption | decide | simp)))

private theorem EbaseAlt1_fail_of_lpar_child_rest {l0 : Locs}
    {e : PT} {pE rest : List (Token × Locs)}
    (hvalide : validLptree cmlG e) (hheade : treeHead e = .nt (mkNT .nE))
    (hfrE : realFringe e = pE.map CompleteTK) :
    ∃ fl fe, PegEval cmlPEG ((.lparT, l0) :: (pE ++ rest), EbaseAlt1)
      (.failure fl fe) := by
  have hpos : 0 < (realFringe e).length :=
    rfringe_length_not_nullable cmlG (.nt (mkNT .nE)) e
      not_nullable_E (by simpa using hheade) hvalide
  have hpEpos : 0 < pE.length := by
    have h := hpos
    rw [hfrE, List.length_map] at h
    exact h
  cases pE with
  | nil => simp at hpEpos
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hfrCons : realFringe e =
        (Symbol.tok tk, l) :: tl.map CompleteTK := by
      rw [hfrE]
      simp [CompleteTK]
    have hfirst : tk ∈ firstSet cmlG [.nt (mkNT .nE)] := by
      have h := rfirstSet_nonempty_fringe e tk l (tl.map CompleteTK)
        cmlG ⟨hfrCons, hvalide⟩
      rwa [hheade] at h
    have hne : tk ≠ .rparT := by
      intro heq
      subst heq
      exact rpar_notin_firstSet_nE hfirst
    exact EbaseAlt1_fail_of_second_ne (l0 := l0)
      (rest := ((tk, l) :: tl) ++ rest)
      ⟨tk, l, tl ++ rest, rfl, hne⟩

private theorem EbaseAlt_nt_success {subs : List PT}
    {pfx sfx : List (Token × Locs)}
    {pre suffix : List CmlRule} {a : CmlRule}
    {eo : Option (Locs × List HolChar)}
    (hpre : ∀ b ∈ pre, ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b)
      (.failure fl fe))
    (ha : PegEval cmlPEG (pfx ++ sfx, a)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo))
    (hlist : EbaseAlts = pre ++ a :: suffix) :
    ∃ eo', PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbase) id)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo') := by
  obtain ⟨eo', hChoice⟩ := peg_choicel_prefix_success cmlPEG pre a suffix
    hpre ha
  refine ⟨eo', ?_⟩
  apply peg_nt_of_rule cmlPEG_rules_nEbase_rule
  simpa [hlist] using hChoice

private theorem complete_Ebase_list_branch (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEbase) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEbase)
    (hfringe : realFringe (mkNd (mkNT .nEbase) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.tok .lbrackT, .tok .rbrackT] ∨
      subs.map treeHead =
        [.tok .lbrackT, .nt (mkNT .nElist1), .tok .rbrackT]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbase) id)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
  obtain ⟨eo, hAlt⟩ := eval_tok_opt_nt_tok_alt (N := .nEbase)
    (Inner := .nElist1) (tok1 := .lbrackT) (tok2 := .rbrackT)
    (f := bindNT .nEbase)
    (hdomInner := by complete_dom)
    (hstopTok2 := rbrack_mem_stoppers_nElist1)
    (hnotFirst := rbrack_notin_firstSet_nElist1)
    (hmemInner := by ntsMem)
    (hnotPeg0Inner := notPeg0_nElist1)
    subs ih hvalid pfx sfx hfringe hprod
  have hAlt3 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt3)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
    dsimp [EbaseAlt3]
    exact hAlt
  have hcons : ∃ tl, subs.map treeHead = .tok .lbrackT :: tl := by
    rcases hprod with hprod | hprod
    · exact ⟨[.tok .rbrackT], by simpa using hprod⟩
    · exact ⟨[.nt (mkNT .nElist1), .tok .rbrackT],
        by simpa using hprod⟩
  obtain ⟨tl, htl⟩ := hcons
  obtain ⟨l, rest, hpfx⟩ := pfx_cons_of_prod_tok (N := .nEbase)
    hvalid hfringe htl
  have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1, EbaseAlt2] : List CmlRule),
      ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl
    all_goals
      rw [hpfx, List.cons_append]
      ebase_alt_fail (.lbrackT) (l) (rest ++ sfx)
  exact EbaseAlt_nt_success
    (pre := [EbaseAlt0, EbaseAlt1, EbaseAlt2])
    (suffix := [EbaseAlt4, EbaseAlt5, EbaseAlt6, EbaseAlt7])
    (a := EbaseAlt3) hpre hAlt3 (by simp [EbaseAlts])

private theorem complete_Ebase_unit_branch (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEbase) subs))
    (pfx sfx : List (Token × Locs))
    (hfringe : realFringe (mkNd (mkNT .nEbase) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.tok .lparT, .tok .rparT]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbase) id)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
  obtain ⟨_, _, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Ebase
  obtain ⟨lp, xs, rfl, hheadlp, hmap1⟩ := children_cons hprod
  obtain ⟨rp, zs, rfl, hheadrp, hmapzs⟩ := children_cons hmap1
  have hzs : zs = [] := children_nil hmapzs
  subst hzs
  have hfrEq : realFringe lp ++ realFringe rp = pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfrflat
  obtain ⟨pLp, pRp, hpLp1, hfrlp, hfrrp⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe lp) (realFringe rp)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨l0, rfl, hpLp⟩ := leaf_of_head_tok hheadlp hfrlp.symm
  obtain ⟨lr, rfl, hpRp⟩ := leaf_of_head_tok hheadrp hfrrp.symm
  have hpfx : pfx = [(.lparT, l0), (.rparT, lr)] := by
    rw [hpLp1, hpLp, hpRp]
    rfl
  let r1 : List (Token × Locs) := (.rparT, lr) :: sfx
  have hLparTok : PegEval cmlPEG
      (((.lparT, l0) :: r1), tokeq .lparT)
      (.success r1 (mktokLf (.lparT, l0)) none) :=
    pegEval_tokeq_self cmlPEG .lparT l0 r1
  have hRparTok : PegEval cmlPEG (((.rparT, lr) :: sfx), tokeq .rparT)
      (.success sfx (mktokLf (.rparT, lr)) none) :=
    pegEval_tokeq_self cmlPEG .rparT lr sfx
  have hRparSeq := peg_seql_single_success cmlPEG (tokeq .rparT) id hRparTok
  have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
    [tokeq .rparT] (bindNT .nEbase) hLparTok hRparSeq
  have hinput : pfx ++ sfx = (.lparT, l0) :: r1 := by
    rw [hpfx]
    rfl
  have hAlt1 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt1)
      (.success sfx [mkNd (mkNT .nEbase)
        [.leaf (.tok .lparT, l0), .leaf (.tok .rparT, lr)]] none) := by
    dsimp [EbaseAlt1]
    rw [hinput]
    simpa [bindNT, bindNT0, mkNd, mktokLf, r1] using hAll
  have hfail0 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt0)
      (.failure fl fe) := by
    rw [hinput]
    exact EbaseAlt0_fail_of_notin (tk := .lparT) (l := l0)
      (rest := r1) lpar_notin_firstSet_nEliteral
  have hpre : ∀ b ∈ ([EbaseAlt0] : List CmlRule),
      ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
    intro b hb
    simp only [List.mem_singleton] at hb
    subst b
    exact hfail0
  exact EbaseAlt_nt_success
    (pre := [EbaseAlt0])
    (suffix := [EbaseAlt2, EbaseAlt3, EbaseAlt4, EbaseAlt5, EbaseAlt6,
      EbaseAlt7])
    (a := EbaseAlt1) hpre hAlt1 (by simp [EbaseAlts])

private theorem complete_Ebase_Eseq_branch (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEbase) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEbase)
    (hfringe : realFringe (mkNd (mkNT .nEbase) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead =
      [.tok .lparT, .nt (mkNT .nEseq), .tok .rparT]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbase) id)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
  obtain ⟨_, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Ebase
  obtain ⟨lp, xs, rfl, hheadlp, hmap1⟩ := children_cons hprod
  obtain ⟨qpt, xs2, rfl, hheadqpt, hmap2⟩ := children_cons hmap1
  obtain ⟨rp, zs, rfl, hheadrp, hmapzs⟩ := children_cons hmap2
  have hzs : zs = [] := children_nil hmapzs
  subst hzs
  have hvalidq : validLptree cmlG qpt := hchildren qpt (by simp)
  have hfrEq : realFringe lp ++ realFringe qpt ++ realFringe rp =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfrflat
  obtain ⟨pLp, rest1, hpLp1, hfrlp, hrest1⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe lp)
      (realFringe qpt ++ realFringe rp)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨pQ, pRp, hrest2, hfrq, hfrrp⟩ :=
    map_eq_append_split CompleteTK rest1 (realFringe qpt) (realFringe rp)
      (by simpa [List.append_assoc] using hrest1)
  obtain ⟨l0, rfl, hpLp⟩ :=
    leaf_of_head_tok hheadlp hfrlp.symm
  obtain ⟨lr, rfl, hpRp⟩ :=
    leaf_of_head_tok hheadrp hfrrp.symm
  have hpfxBase : pfx = [(.lparT, l0)] ++ pQ ++ [(.rparT, lr)] := by
    rw [hpLp1, hrest2, hpRp, hpLp]
    simp
  have hfrq' : realFringe qpt = pQ.map CompleteTK := hfrq.symm
  have hvalidq' : validLptree cmlG qpt := hvalidq
  obtain ⟨qsubs, rfl⟩ := treeHead_nt_mkNode qpt .nEseq pQ
    ⟨hheadqpt, hvalidq', hfrq'⟩
  obtain ⟨qprodF, qchildren, qflat⟩ :=
    complete_node_parts hvalidq hfrq.symm cmlG_fapply_Eseq
  have hprodq : qsubs.map treeHead =
      [.nt (mkNT .nE), .tok .semicolonT, .nt (mkNT .nEseq)] ∨
      qsubs.map treeHead = [.nt (mkNT .nE)] := by
    simpa using qprodF
  rcases hprodq with hprodq | hprodq
  · obtain ⟨e, xs3, rfl, hheade, hmapq1⟩ := children_cons hprodq
    obtain ⟨sep, xs4, rfl, hheadsep, hmapq2⟩ := children_cons hmapq1
    obtain ⟨seq, zs2, rfl, hheadseq, hmapqzs⟩ := children_cons hmapq2
    have hzs2 : zs2 = [] := children_nil hmapqzs
    subst hzs2
    have hvalide : validLptree cmlG e := qchildren e (by simp)
    have hvalidseq : validLptree cmlG seq := qchildren seq (by simp)
    have hfrqEq' : realFringe e ++ realFringe sep ++ realFringe seq =
        pQ.map CompleteTK := by
      simpa [List.append_assoc] using qflat
    obtain ⟨pE, restE, hpE, hfrE, hrestE⟩ :=
      map_eq_append_split CompleteTK pQ (realFringe e)
        (realFringe sep ++ realFringe seq)
        (by simpa [List.append_assoc] using hfrqEq'.symm)
    obtain ⟨pSep, pSeq, hrestES, hfrsep, hfrseq⟩ :=
      map_eq_append_split CompleteTK restE (realFringe sep) (realFringe seq)
        hrestE
    obtain ⟨ls, rfl, hpSep⟩ :=
      leaf_of_head_tok hheadsep hfrsep.symm
    have hpfx : pfx = (.lparT, l0) ::
        (pE ++ ((.semicolonT, ls) :: (pSeq ++ [(.rparT, lr)]))) := by
      rw [hpfxBase, hpE, hrestES, hpSep]
      simp [List.append_assoc, List.cons_append]
    let parent : PT := mkNd (mkNT .nEbase)
      [.leaf (.tok .lparT, l0),
        mkNd (mkNT .nEseq) [e, .leaf (.tok .semicolonT, ls), seq],
        .leaf (.tok .rparT, lr)]
    have hfringeParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa [hpfx] using hfringe
    have hrelE : parsingRel e parent := by
      apply parsingRel_of_fringe_lt
      rw [hfringeParent, hpfx, hfrE.symm]
      simp only [List.length_map, List.length_append, List.length_cons,
        List.length_nil]
      omega
    have hrelSeq : parsingRel seq parent := by
      apply parsingRel_of_fringe_lt
      rw [hfringeParent, hpfx, hfrseq.symm]
      simp only [List.length_map, List.length_append, List.length_cons,
        List.length_nil]
      omega
    let r2 : List (Token × Locs) := (.rparT, lr) :: sfx
    let r1 : List (Token × Locs) :=
      (.semicolonT, ls) :: (pSeq ++ r2)
    have hstopE : r1 ≠ [] → (holHd r1).1 ∈ stoppers .nE := by
      intro _
      simpa [r1, holHd] using semicolon_mem_stoppers_nE
    obtain ⟨eoE, hERaw⟩ := complete_child_auto parent e ih hrelE .nE
      (by complete_dom) pE r1 hvalide (by simpa using hheade) hstopE
      hfrE.symm
    have hEEval : PegEval cmlPEG (pE ++ r1, pnt .nE)
        (.success r1 [e] eoE) := by
      simpa [pnt] using hERaw
    have hstopSeq : r2 ≠ [] → (holHd r2).1 ∈ stoppers .nEseq := by
      intro _
      simpa [r2, holHd] using rpar_mem_stoppers_nEseq
    obtain ⟨eoSeq, hSeqRaw⟩ := complete_child_auto parent seq ih hrelSeq
      .nEseq (by complete_dom) pSeq r2 hvalidseq
      (by simpa using hheadseq) hstopSeq hfrseq.symm
    have hSeqEval : PegEval cmlPEG (pSeq ++ r2, pnt .nEseq)
        (.success r2 [seq] eoSeq) := by
      simpa [pnt] using hSeqRaw
    have hSemTok : PegEval cmlPEG
        (((.semicolonT, ls) :: (pSeq ++ r2)), tokeq .semicolonT)
        (.success (pSeq ++ r2) (mktokLf (.semicolonT, ls)) none) :=
      pegEval_tokeq_self cmlPEG .semicolonT ls (pSeq ++ r2)
    have hRparTok : PegEval cmlPEG (((.rparT, lr) :: sfx), tokeq .rparT)
        (.success sfx (mktokLf (.rparT, lr)) none) :=
      pegEval_tokeq_self cmlPEG .rparT lr sfx
    have hRparSeq := peg_seql_single_success cmlPEG (tokeq .rparT) id hRparTok
    have hTailSeq := peg_seql_cons_success cmlPEG (pnt .nEseq)
      [tokeq .rparT] id hSeqEval hRparSeq
    have hThird := peg_seql_cons_success cmlPEG (tokeq .semicolonT)
      [pnt .nEseq, tokeq .rparT] id hSemTok hTailSeq
    have hRparFail : PegEval cmlPEG
        (((.semicolonT, ls) :: (pSeq ++ r2)), tokeq .rparT)
        (.failure ls cmlPEG.tokFalse) :=
      pegEval_tokeq_failure_ne cmlPEG .rparT (tk := .semicolonT)
        (l := ls) (rest := pSeq ++ r2) (by simp)
    have hCommaFail : PegEval cmlPEG
        (((.semicolonT, ls) :: (pSeq ++ r2)),
          seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id)
        (.failure ls cmlPEG.tokFalse) :=
      peg_seql_tok_fail_of_ne (t := .commaT) (tk := .semicolonT) (l := ls)
        (i := pSeq ++ r2) [pnt .nElist1, tokeq .rparT] id (by simp)
    obtain ⟨eoC, hChoice⟩ := peg_choicel_prefix_success cmlPEG
      [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id]
      (seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id) []
      (by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact ⟨ls, cmlPEG.tokFalse, hRparFail⟩
        · exact ⟨ls, cmlPEG.tokFalse, hCommaFail⟩) hThird
    have hChoiceSeq := peg_seql_single_success cmlPEG
      (choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]) id hChoice
    have hESeq := peg_seql_cons_success cmlPEG (pnt .nE)
      [choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
      id hEEval hChoiceSeq
    have hLparTok : PegEval cmlPEG
        (((.lparT, l0) :: (pE ++ r1)), tokeq .lparT)
        (.success (pE ++ r1) (mktokLf (.lparT, l0)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l0 (pE ++ r1)
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [pnt .nE, choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
      pegEbaseParenFn hLparTok hESeq
    have hinput : pfx ++ sfx =
        (.lparT, l0) :: (pE ++ r1) := by
      rw [hpfx]
      dsimp [r1, r2]
      simp [List.append_assoc]
    have hAlt2 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt2)
        (.success sfx [mkNd (mkNT .nEbase)
          [.leaf (.tok .lparT, l0),
            mkNd (mkNT .nEseq) [e, .leaf (.tok .semicolonT, ls), seq],
            .leaf (.tok .rparT, lr)]] none) := by
      dsimp [EbaseAlt2]
      rw [hinput]
      simpa [pegEbaseParen, pegEbaseParenFn, destLf, destTokSym,
        mktokLf, bindNT, bindNT0, mkNd] using hAll
    have hfail0 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt0)
        (.failure fl fe) := by
      rw [hinput]
      exact EbaseAlt0_fail_of_notin (tk := .lparT) (l := l0)
        (rest := pE ++ r1) lpar_notin_firstSet_nEliteral
    have hfail1 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt1)
        (.failure fl fe) := by
      rw [hinput]
      exact EbaseAlt1_fail_of_lpar_child_rest (l0 := l0)
        (e := e) (pE := pE) (rest := r1) hvalide
        (by simpa using hheade) hfrE.symm
    have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hfail0
      · exact hfail1
    exact EbaseAlt_nt_success
      (pre := [EbaseAlt0, EbaseAlt1])
      (suffix := [EbaseAlt3, EbaseAlt4, EbaseAlt5, EbaseAlt6, EbaseAlt7])
      (a := EbaseAlt2) hpre hAlt2 (by simp [EbaseAlts])
  · obtain ⟨e, rfl, hheade⟩ := List.map_eq_singleton_iff.mp hprodq
    have hvalide : validLptree cmlG e := qchildren e (by simp)
    have hfrE : realFringe e = pQ.map CompleteTK := by
      simpa [realFringe_mkNd] using hfrq.symm
    let parent : PT := mkNd (mkNT .nEbase)
      [.leaf (.tok .lparT, l0), mkNd (mkNT .nEseq) [e],
        .leaf (.tok .rparT, lr)]
    have hfringeParent : realFringe parent = pfx.map CompleteTK := by
      dsimp [parent]
      simpa using hfringe
    have hrelE : parsingRel e parent := by
      apply parsingRel_of_fringe_lt
      rw [hfringeParent, hpfxBase, hfrE]
      simp only [List.length_map, List.length_append, List.length_cons,
        List.length_nil]
      omega
    let r1 : List (Token × Locs) := (.rparT, lr) :: sfx
    have hstopE : r1 ≠ [] → (holHd r1).1 ∈ stoppers .nE := by
      intro _
      simpa [r1, holHd] using rpar_mem_stoppers_nE
    obtain ⟨eoE, hERaw⟩ := complete_child_auto parent e ih hrelE .nE
      (by complete_dom) pQ r1 hvalide (by simpa using hheade) hstopE hfrE
    have hEEval : PegEval cmlPEG (pQ ++ r1, pnt .nE)
        (.success r1 [e] eoE) := by
      simpa [pnt] using hERaw
    have hRparTok : PegEval cmlPEG (((.rparT, lr) :: sfx), tokeq .rparT)
        (.success sfx (mktokLf (.rparT, lr)) none) :=
      pegEval_tokeq_self cmlPEG .rparT lr sfx
    obtain ⟨eoC, hChoice⟩ := choicel_succ_first cmlPEG (tokeq .rparT)
      [seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]
      hRparTok
    have hChoiceSeq := peg_seql_single_success cmlPEG
      (choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]) id hChoice
    have hESeq := peg_seql_cons_success cmlPEG (pnt .nE)
      [choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
      id hEEval hChoiceSeq
    have hLparTok : PegEval cmlPEG
        (((.lparT, l0) :: (pQ ++ r1)), tokeq .lparT)
        (.success (pQ ++ r1) (mktokLf (.lparT, l0)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l0 (pQ ++ r1)
    have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
      [pnt .nE, choicelCml [tokeq .rparT,
        seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
        seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
      pegEbaseParenFn hLparTok hESeq
    have hinput : pfx ++ sfx =
        (.lparT, l0) :: (pQ ++ r1) := by
      rw [hpfxBase]
      dsimp [r1]
      simp [List.append_assoc]
    have hAlt2 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt2)
        (.success sfx [mkNd (mkNT .nEbase)
          [.leaf (.tok .lparT, l0), mkNd (mkNT .nEseq) [e],
            .leaf (.tok .rparT, lr)]] none) := by
      dsimp [EbaseAlt2]
      rw [hinput]
      simpa [pegEbaseParen, pegEbaseParenFn, destLf, destTokSym,
        mktokLf, bindNT, bindNT0, mkNd] using hAll
    have hfail0 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt0)
        (.failure fl fe) := by
      rw [hinput]
      exact EbaseAlt0_fail_of_notin (tk := .lparT) (l := l0)
        (rest := pQ ++ r1) lpar_notin_firstSet_nEliteral
    have hfail1 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt1)
        (.failure fl fe) := by
      rw [hinput]
      exact EbaseAlt1_fail_of_lpar_child_rest (l0 := l0)
        (e := e) (pE := pQ) (rest := r1) hvalide
        (by simpa using hheade) hfrE
    have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl
      · exact hfail0
      · exact hfail1
    exact EbaseAlt_nt_success
      (pre := [EbaseAlt0, EbaseAlt1])
      (suffix := [EbaseAlt3, EbaseAlt4, EbaseAlt5, EbaseAlt6, EbaseAlt7])
      (a := EbaseAlt2) hpre hAlt2 (by simp [EbaseAlts])

private theorem complete_Ebase_Etuple_branch (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEbase) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEbase)
    (hfringe : realFringe (mkNd (mkNT .nEbase) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT .nEtuple)]) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbase) id)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
  obtain ⟨_, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Ebase
  obtain ⟨qpt, rfl, hheadq⟩ := List.map_eq_singleton_iff.mp hprod
  have hvalidq : validLptree cmlG qpt := hchildren qpt (by simp)
  have hfrq : realFringe qpt = pfx.map CompleteTK := by
    simpa using hfrflat
  obtain ⟨qsubs, rfl⟩ := treeHead_nt_mkNode qpt .nEtuple pfx
    ⟨hheadq, hvalidq, hfrq⟩
  obtain ⟨qprodF, qchildren, qflat⟩ :=
    complete_node_parts hvalidq hfrq cmlG_fapply_Etuple
  have hprodq : qsubs.map treeHead =
      [.tok .lparT, .nt (mkNT .nElist2), .tok .rparT] := by
    simpa using qprodF
  obtain ⟨lp, xs, rfl, hheadlp, hmap1⟩ := children_cons hprodq
  obtain ⟨elist2, xs2, rfl, hheadelist, hmap2⟩ := children_cons hmap1
  obtain ⟨rp, zs, rfl, hheadrp, hmapzs⟩ := children_cons hmap2
  have hzs : zs = [] := children_nil hmapzs
  subst hzs
  have hvalidelist : validLptree cmlG elist2 := qchildren elist2 (by simp)
  have hfrEq : realFringe lp ++ realFringe elist2 ++ realFringe rp =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using qflat
  obtain ⟨pLp, rest1, hpLp1, hfrlp, hrest1⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe lp)
      (realFringe elist2 ++ realFringe rp)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨pEl, pRp, hrest2, hfrel, hfrrp⟩ :=
    map_eq_append_split CompleteTK rest1 (realFringe elist2) (realFringe rp)
      (by simpa [List.append_assoc] using hrest1)
  obtain ⟨l0, rfl, hpLp⟩ := leaf_of_head_tok hheadlp hfrlp.symm
  obtain ⟨lr, rfl, hpRp⟩ := leaf_of_head_tok hheadrp hfrrp.symm
  have hpfxBase : pfx = [(.lparT, l0)] ++ pEl ++ [(.rparT, lr)] := by
    rw [hpLp1, hrest2, hpLp, hpRp]
    simp
  obtain ⟨esubs, rfl⟩ := treeHead_nt_mkNode elist2 .nElist2 pEl
    ⟨hheadelist, hvalidelist, hfrel.symm⟩
  obtain ⟨eprodF, echildren, eflat⟩ :=
    complete_node_parts hvalidelist hfrel.symm cmlG_fapply_Elist2
  have hprode : esubs.map treeHead =
      [.nt (mkNT .nE), .tok .commaT, .nt (mkNT .nElist1)] := by
    simpa using eprodF
  obtain ⟨e, es1, rfl, hheade, hmape1⟩ := children_cons hprode
  obtain ⟨sep, es2, rfl, hheadsep, hmape2⟩ := children_cons hmape1
  obtain ⟨es, es3, rfl, hheades, hmapes⟩ := children_cons hmape2
  have hes3 : es3 = [] := children_nil hmapes
  subst hes3
  have hvalide : validLptree cmlG e := echildren e (by simp)
  have hvalides : validLptree cmlG es := echildren es (by simp)
  have hfrelEq : realFringe e ++ realFringe sep ++ realFringe es =
      pEl.map CompleteTK := by
    simpa [List.append_assoc] using eflat
  obtain ⟨pE, restE, hpE, hfrE, hrestE⟩ :=
    map_eq_append_split CompleteTK pEl (realFringe e)
      (realFringe sep ++ realFringe es)
      (by simpa [List.append_assoc] using hfrelEq.symm)
  obtain ⟨pSep, pEs, hrestES, hfrsep, hfres⟩ :=
    map_eq_append_split CompleteTK restE (realFringe sep) (realFringe es)
      hrestE
  obtain ⟨lc, rfl, hpSep⟩ := leaf_of_head_tok hheadsep hfrsep.symm
  have hpfx : pfx = (.lparT, l0) ::
      (pE ++ ((.commaT, lc) :: (pEs ++ [(.rparT, lr)]))) := by
    rw [hpfxBase, hpE, hrestES, hpSep]
    simp [List.append_assoc, List.cons_append]
  let parent : PT := mkNd (mkNT .nEbase)
    [mkNd (mkNT .nEtuple)
      [.leaf (.tok .lparT, l0),
        mkNd (mkNT .nElist2) [e, .leaf (.tok .commaT, lc), es],
        .leaf (.tok .rparT, lr)]]
  have hfringeParent : realFringe parent = pfx.map CompleteTK := by
    dsimp [parent]
    simpa [hpfx] using hfringe
  have hrelE : parsingRel e parent := by
    apply parsingRel_of_fringe_lt
    rw [hfringeParent, hpfx, hfrE.symm]
    simp only [List.length_map, List.length_append, List.length_cons,
      List.length_nil]
    omega
  have hrelEs : parsingRel es parent := by
    apply parsingRel_of_fringe_lt
    rw [hfringeParent, hpfx, hfres.symm]
    simp only [List.length_map, List.length_append, List.length_cons,
      List.length_nil]
    omega
  let r2 : List (Token × Locs) := (.rparT, lr) :: sfx
  let r1 : List (Token × Locs) :=
    (.commaT, lc) :: (pEs ++ r2)
  have hstopE : r1 ≠ [] → (holHd r1).1 ∈ stoppers .nE := by
    intro _
    simpa [r1, holHd] using comma_mem_stoppers_nE
  obtain ⟨eoE, hERaw⟩ := complete_child_auto parent e ih hrelE .nE
    (by complete_dom) pE r1 hvalide (by simpa using hheade) hstopE
    hfrE.symm
  have hEEval : PegEval cmlPEG (pE ++ r1, pnt .nE)
      (.success r1 [e] eoE) := by
    simpa [pnt] using hERaw
  have hstopEs : r2 ≠ [] → (holHd r2).1 ∈ stoppers .nElist1 := by
    intro _
    simpa [r2, holHd] using rpar_mem_stoppers_nElist1
  obtain ⟨eoEs, hEsRaw⟩ := complete_child_auto parent es ih hrelEs
    .nElist1 (by complete_dom) pEs r2 hvalides
    (by simpa using hheades) hstopEs hfres.symm
  have hEsEval : PegEval cmlPEG (pEs ++ r2, pnt .nElist1)
      (.success r2 [es] eoEs) := by
    simpa [pnt] using hEsRaw
  have hCommaTok : PegEval cmlPEG
      (((.commaT, lc) :: (pEs ++ r2)), tokeq .commaT)
      (.success (pEs ++ r2) (mktokLf (.commaT, lc)) none) :=
    pegEval_tokeq_self cmlPEG .commaT lc (pEs ++ r2)
  have hRparTok : PegEval cmlPEG (((.rparT, lr) :: sfx), tokeq .rparT)
      (.success sfx (mktokLf (.rparT, lr)) none) :=
    pegEval_tokeq_self cmlPEG .rparT lr sfx
  have hRparSeq := peg_seql_single_success cmlPEG (tokeq .rparT) id hRparTok
  have hEsSeq := peg_seql_cons_success cmlPEG (pnt .nElist1)
    [tokeq .rparT] id hEsEval hRparSeq
  have hSecond := peg_seql_cons_success cmlPEG (tokeq .commaT)
    [pnt .nElist1, tokeq .rparT] id hCommaTok hEsSeq
  have hRparFail : PegEval cmlPEG
      (((.commaT, lc) :: (pEs ++ r2)), tokeq .rparT)
      (.failure lc cmlPEG.tokFalse) :=
    pegEval_tokeq_failure_ne cmlPEG .rparT (tk := .commaT)
      (l := lc) (rest := pEs ++ r2) (by simp)
  obtain ⟨eoC, hChoice⟩ := peg_choicel_prefix_success cmlPEG
    [tokeq .rparT]
    (seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id)
    [seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]
    (by
      intro b hb
      simp only [List.mem_singleton] at hb
      subst b
      exact ⟨lc, cmlPEG.tokFalse, hRparFail⟩) hSecond
  have hChoiceSeq := peg_seql_single_success cmlPEG
    (choicelCml [tokeq .rparT,
      seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
      seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]) id hChoice
  have hESeq := peg_seql_cons_success cmlPEG (pnt .nE)
    [choicelCml [tokeq .rparT,
      seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
      seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
    id hEEval hChoiceSeq
  have hLparTok : PegEval cmlPEG
      (((.lparT, l0) :: (pE ++ r1)), tokeq .lparT)
      (.success (pE ++ r1) (mktokLf (.lparT, l0)) none) :=
    pegEval_tokeq_self cmlPEG .lparT l0 (pE ++ r1)
  have hAll := peg_seql_cons_success cmlPEG (tokeq .lparT)
    [pnt .nE, choicelCml [tokeq .rparT,
      seqlCml [tokeq .commaT, pnt .nElist1, tokeq .rparT] id,
      seqlCml [tokeq .semicolonT, pnt .nEseq, tokeq .rparT] id]]
    pegEbaseParenFn hLparTok hESeq
  have hinput : pfx ++ sfx =
      (.lparT, l0) :: (pE ++ r1) := by
    rw [hpfx]
    dsimp [r1, r2]
    simp [List.append_assoc]
  have hAlt2 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt2)
      (.success sfx [mkNd (mkNT .nEbase)
        [mkNd (mkNT .nEtuple)
          [.leaf (.tok .lparT, l0),
            mkNd (mkNT .nElist2) [e, .leaf (.tok .commaT, lc), es],
            .leaf (.tok .rparT, lr)]]] none) := by
    dsimp [EbaseAlt2]
    rw [hinput]
    simpa [pegEbaseParen, pegEbaseParenFn, destLf, destTokSym,
      mktokLf, bindNT, bindNT0, mkNd] using hAll
  have hfail0 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt0)
      (.failure fl fe) := by
    rw [hinput]
    exact EbaseAlt0_fail_of_notin (tk := .lparT) (l := l0)
      (rest := pE ++ r1) lpar_notin_firstSet_nEliteral
  have hfail1 : ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, EbaseAlt1)
      (.failure fl fe) := by
    rw [hinput]
    exact EbaseAlt1_fail_of_lpar_child_rest (l0 := l0)
      (e := e) (pE := pE) (rest := r1) hvalide
      (by simpa using hheade) hfrE.symm
  have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1] : List CmlRule),
      ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
    intro b hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hfail0
    · exact hfail1
  exact EbaseAlt_nt_success
    (pre := [EbaseAlt0, EbaseAlt1])
    (suffix := [EbaseAlt3, EbaseAlt4, EbaseAlt5, EbaseAlt6, EbaseAlt7])
    (a := EbaseAlt2) hpre hAlt2 (by simp [EbaseAlts])

theorem complete_nEbase (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nEbase) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nEbase) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nEbase)
    (hfringe : realFringe (mkNd (mkNT .nEbase) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nEbase) id)
      (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
  obtain ⟨hprodF, _, _⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_Ebase
  have hprod :
      subs.map treeHead =
        [.tok .lparT, .nt (mkNT .nEseq), .tok .rparT] ∨
      subs.map treeHead = [.nt (mkNT .nEtuple)] ∨
      subs.map treeHead = [.tok .lparT, .tok .rparT] ∨
      subs.map treeHead = [.nt (mkNT .nFQV)] ∨
      subs.map treeHead = [.nt (mkNT .nConstructorName)] ∨
      subs.map treeHead = [.nt (mkNT .nEliteral)] ∨
      subs.map treeHead =
        [.tok .letT, .nt (mkNT .nLetDecs), .tok .inT, .nt (mkNT .nEseq),
          .tok .endT] ∨
      subs.map treeHead = [.tok .lbrackT, .tok .rbrackT] ∨
      subs.map treeHead =
        [.tok .lbrackT, .nt (mkNT .nElist1), .tok .rbrackT] ∨
      subs.map treeHead = [.tok .opT, .nt (mkNT .nOpID)] := by
    simpa using hprodF
  rcases hprod with hprod | hprod | hprod | hprod | hprod | hprod | hprod |
      hprod | hprod | hprod
  · exact complete_Ebase_Eseq_branch subs ih hvalid pfx sfx hstop hfringe
      hprod
  · exact complete_Ebase_Etuple_branch subs ih hvalid pfx sfx hstop hfringe
      hprod
  · exact complete_Ebase_unit_branch subs ih hvalid pfx sfx hfringe hprod
  · obtain ⟨eo, hAlt⟩ := eval_pegf_pnt_alt (N := .nEbase) (N1 := .nFQV)
      (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe (by simpa using hprod)
    have hAlt5 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt5)
        (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
      dsimp [EbaseAlt5]
      exact hAlt
    obtain ⟨tk, l, tl, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nEbase) (X := .nFQV) hvalid hfringe
      (by simpa using hprod) not_nullable_FQV
    obtain ⟨hnotLit, hneLpar, hneLbrack, hneLet⟩ := nFQV_head_facts hfirst
    have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3,
        EbaseAlt4] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        ebase_alt_fail (tk) (l) (tl ++ sfx)
    exact EbaseAlt_nt_success
      (pre := [EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3, EbaseAlt4])
      (suffix := [EbaseAlt6, EbaseAlt7])
      (a := EbaseAlt5) hpre hAlt5 (by simp [EbaseAlts])
  · obtain ⟨eo, hAlt⟩ := eval_pegf_pnt_alt (N := .nEbase)
      (N1 := .nConstructorName)
      (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe (by simpa using hprod)
    have hAlt6 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt6)
        (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
      dsimp [EbaseAlt6]
      exact hAlt
    obtain ⟨tk, l, tl, hpfx, hfirst⟩ := pfx_cons_of_single_nt
      (N := .nEbase) (X := .nConstructorName) hvalid hfringe
      (by simpa using hprod) not_nullable_ConstructorName
    obtain ⟨hnotLit, hneLpar, hneLbrack, hneLet, hnotFQV⟩ :=
      nConstructorName_head_facts hfirst
    have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3,
        EbaseAlt4, EbaseAlt5] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        ebase_alt_fail (tk) (l) (tl ++ sfx)
    exact EbaseAlt_nt_success
      (pre := [EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3, EbaseAlt4,
        EbaseAlt5])
      (suffix := [EbaseAlt7])
      (a := EbaseAlt6) hpre hAlt6 (by simp [EbaseAlts])
  · obtain ⟨eo, hAlt⟩ := eval_pegf_pnt_alt (N := .nEbase)
      (N1 := .nEliteral)
      (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      (hrankHead := by simp [ntRank])
      subs ih hvalid pfx sfx hstop hfringe (by simpa using hprod)
    have hAlt0 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt0)
        (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
      dsimp [EbaseAlt0]
      exact hAlt
    exact EbaseAlt_nt_success
      (pre := [])
      (suffix := [EbaseAlt1, EbaseAlt2, EbaseAlt3, EbaseAlt4, EbaseAlt5,
        EbaseAlt6, EbaseAlt7])
      (a := EbaseAlt0) (by
        intro b hb
        simp at hb) hAlt0
      (by simp [EbaseAlts])
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_tok_nt_tok_alt (N := .nEbase)
      (N1 := .nLetDecs) (N2 := .nEseq)
      (tok1 := .letT) (tok2 := .inT) (tok3 := .endT)
      (hdom1 := by complete_dom) (hdom2 := by complete_dom)
      (hstopTok2 := inT_mem_stoppers_nLetDecs)
      (hstopTok3 := endT_mem_stoppers_nEseq)
      subs ih hvalid pfx sfx hfringe (by simpa using hprod)
    have hAlt4 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt4)
        (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
      dsimp [EbaseAlt4]
      exact hAlt
    obtain ⟨l, restA, hpfx⟩ := pfx_cons_of_prod_tok (N := .nEbase)
      hvalid hfringe (by simpa using hprod)
    have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1, EbaseAlt2,
        EbaseAlt3] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        ebase_alt_fail (.letT) (l) (restA ++ sfx)
    exact EbaseAlt_nt_success
      (pre := [EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3])
      (suffix := [EbaseAlt5, EbaseAlt6, EbaseAlt7])
      (a := EbaseAlt4) hpre hAlt4 (by simp [EbaseAlts])
  · exact complete_Ebase_list_branch subs ih hvalid pfx sfx hstop
      hfringe (Or.inl (by simpa using hprod))
  · exact complete_Ebase_list_branch subs ih hvalid pfx sfx hstop
      hfringe (Or.inr (by simpa using hprod))
  · obtain ⟨eo, hAlt⟩ := eval_tok_nt_alt (N := .nEbase) (N1 := .nOpID)
      (tok1 := .opT)
      (hdom1 := by complete_dom)
      (hsubN1 := by
        intro t _
        simp [stoppers])
      subs ih hvalid pfx sfx hstop hfringe (by simpa using hprod)
    have hAlt7 : PegEval cmlPEG (pfx ++ sfx, EbaseAlt7)
        (.success sfx [mkNd (mkNT .nEbase) subs] eo) := by
      dsimp [EbaseAlt7]
      exact hAlt
    obtain ⟨l, restA, hpfx⟩ := pfx_cons_of_prod_tok (N := .nEbase)
      hvalid hfringe (by simpa using hprod)
    have hpre : ∀ b ∈ ([EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3,
        EbaseAlt4, EbaseAlt5, EbaseAlt6] : List CmlRule),
        ∃ fl fe, PegEval cmlPEG (pfx ++ sfx, b) (.failure fl fe) := by
      intro b hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        rw [hpfx, List.cons_append]
        ebase_alt_fail (.opT) (l) (restA ++ sfx)
    exact EbaseAlt_nt_success
      (pre := [EbaseAlt0, EbaseAlt1, EbaseAlt2, EbaseAlt3, EbaseAlt4,
        EbaseAlt5, EbaseAlt6])
      (suffix := [])
      (a := EbaseAlt7) hpre hAlt7 (by simp [EbaseAlts])

end Flapjack.CakeParser
