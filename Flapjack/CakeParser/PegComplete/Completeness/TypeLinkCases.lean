module

public import Flapjack.CakeParser.PegComplete.Completeness.ChoiceShapes
public import Flapjack.CakeParser.PegComplete.Completeness.RemainingFixedCases

@[expose] public section

/-! Completeness cases with nested `pegLinfix` type declarations of
`completeness` in `pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem not_nullable_TypeName : ¬ nullable cmlG [.nt (mkNT .nTypeName)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  have hf : holFapply cmlG.rules (mkNT .nTypeName) = prods :=
    holFapply_of_lookup hlook
  rw [cmlG_fapply_TypeName] at hf
  have hr' : r = [.nt (mkNT .nUQTyOp)] ∨
      r = [.tok .lparT, .nt (mkNT .nTyVarList), .tok .rparT,
        .nt (mkNT .nUQTyOp)] ∨
      (∃ m, r = [.tok (.tyvarT m), .nt (mkNT .nUQTyOp)]) := by
    have hm := hmem
    rw [← hf] at hm
    simpa using hm
  rcases hr' with rfl | rfl | ⟨m, rfl⟩
  · exact not_nullable_cons_of not_nullable_UQTyOp [] hr
  · exact nullable_CONS_TOK cmlG .lparT
      [.nt (mkNT .nTyVarList), .tok .rparT, .nt (mkNT .nUQTyOp)] hr
  · exact nullable_CONS_TOK cmlG (.tyvarT m)
      [.nt (mkNT .nUQTyOp)] hr

private theorem not_nullable_DtypeDecl :
    ¬ nullable cmlG [.nt (mkNT .nDtypeDecl)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  have hf : holFapply cmlG.rules (mkNT .nDtypeDecl) = prods :=
    holFapply_of_lookup hlook
  rw [cmlG_fapply_DtypeDecl] at hf
  have hr' : r = [.nt (mkNT .nTypeName), .tok .equalsT,
      .nt (mkNT .nDtypeCons)] := by
    have hm := hmem
    rw [← hf] at hm
    simpa using hm
  subst hr'
  exact not_nullable_cons_of not_nullable_TypeName
    [.tok .equalsT, .nt (mkNT .nDtypeCons)] hr

private theorem not_nullable_Dconstructor :
    ¬ nullable cmlG [.nt (mkNT .nDconstructor)] := by
  rw [mkNT, nullable_CONS_NT]
  rintro ⟨-, -, r, ⟨prods, hlook, hmem⟩, hr⟩
  have hf : holFapply cmlG.rules (mkNT .nDconstructor) = prods :=
    holFapply_of_lookup hlook
  rw [cmlG_fapply_Dconstructor] at hf
  have hr' : r = [.nt (mkNT .nUQConstructorName),
      .nt (mkNT .nTbaseList)] := by
    have hm := hmem
    rw [← hf] at hm
    simpa using hm
  subst hr'
  exact not_nullable_cons_of not_nullable_UQConstructorName
    [.nt (mkNT .nTbaseList)] hr

theorem complete_nTypeDec (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTypeDec) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTypeDec) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeDec)
    (hfringe : realFringe (mkNd (mkNT .nTypeDec) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTypeDec) id)
      (.success sfx [mkNd (mkNT .nTypeDec) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_TypeDec
  have hprod : subs.map treeHead =
      [.tok .datatypeT, .nt (mkNT .nDtypeDecls)] := by
    simpa using hprodF
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, _⟩ := hvalid
  obtain ⟨sp, xs, rfl, hheadsp, hmap1⟩ := children_cons hprod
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
  have hpfx : pfx = (.datatypeT, l) :: pY := by
    rw [hpTok, hpTokeq]
    rfl
  have hSEP : ∀ n, (.tok .andT : Symbol Token Nonterminal) = .nt n →
      ∃ nn, n = mkNT nn ∧ (.nt (mkNT nn) id) ∈ Gexprs cmlPEG ∧
        stoppers nn = Set.univ := by
    intro n hn
    cases hn
  have hCtriv : ∀ n, (.nt (mkNT .nDtypeDecl) : Symbol Token Nonterminal) =
      .nt n → ∃ nn, n = mkNT nn := by
    intro n hn
    simp only [Symbol.nt.injEq] at hn
    exact ⟨.nDtypeDecl, hn.symm⟩
  have handTStop : (.andT : Token) ∈ stoppers .nDtypeDecl := by
    simp [stoppers, firstSet_nTyOp]
  have hfirst : ∀ t, t ∈ firstSet cmlG [.tok .andT] →
      t ∉ stoppers .nDtypeDecls := by
    intro t ht hmem
    rw [firstSet_TOK, Set.mem_singleton_iff] at ht
    subst t
    simp [stoppers] at hmem
  have hCstop : ∀ n, (.nt (mkNT .nDtypeDecl) : Symbol Token Nonterminal) =
      .nt (mkNT n) →
      (∀ t, t ∈ firstSet cmlG [.tok .andT] → t ∈ stoppers n) ∧
      (∀ t, t ∈ stoppers .nDtypeDecls → t ∈ stoppers n) := by
    intro n hn
    simp only [Symbol.nt.injEq, mkNT, Sum.inl.injEq] at hn
    subst n
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      exact handTStop
    · intro t ht
      simp [stoppers] at ht ⊢
      tauto
  have hRuleP : holFapply cmlG.rules (mkNT .nDtypeDecls) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDtypeDecls), .tok .andT,
          .nt (mkNT .nDtypeDecl)] ∨
        rhs = [.nt (mkNT .nDtypeDecl)]) := by
    rw [cmlG_fapply_DtypeDecls]
    funext rhs
    exact propext (or_comm)
  have hGen : ∀ (pt : PT) (pfx0 sfx0 : List (Token × Locs)),
      pfx0.length < pY.length ∧
      (∀ n, treeHead pt = .nt (mkNT n) ∧ sfx0 ≠ [] →
        (holHd sfx0).1 ∈ stoppers n) ∧
      validLptree cmlG pt ∧
      treeHead pt ∈ ({.tok .andT,
        (.nt (mkNT .nDtypeDecl) : Symbol Token Nonterminal)} : Set _) ∧
      realFringe pt = pfx0.map CompleteTK →
      ∃ eo, PegEval cmlPEG (pfx0 ++ sfx0, sym2peg (treeHead pt))
        (.success sfx0 [pt] eo) := by
    intro pt pfx0 sfx0 hprem
    obtain ⟨hlen, hst, hval, hheadSet, hfr⟩ := hprem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hheadSet
    rcases hheadSet with hheadTok | hheadNt
    · have hhead : treeHead pt = .tok .andT := hheadTok
      obtain ⟨loc, rfl, hpfx0⟩ := leaf_of_head_tok hhead hfr
      refine ⟨none, ?_⟩
      have hpe := pegEval_tokeq_self cmlPEG .andT loc sfx0
      simpa [sym2peg, treeHead, hpfx0, mktokLf, List.cons_append] using hpe
    · have hhead : treeHead pt = .nt (mkNT .nDtypeDecl) := hheadNt
      have hrel : parsingRel pt (mkNd (mkNT .nTypeDec)
          [.leaf (.tok .datatypeT, l), y]) := by
        apply parsingRel_of_fringe_lt
        rw [hfringe, hpfx, hfr]
        simp only [List.length_map, List.length_cons]
        omega
      have hstopGen : sfx0 ≠ [] → (holHd sfx0).1 ∈ stoppers .nDtypeDecl :=
        fun hne => hst .nDtypeDecl ⟨hhead, hne⟩
      have hchild := complete_child_auto
        (mkNd (mkNT .nTypeDec) [.leaf (.tok .datatypeT, l), y])
        pt ih hrel .nDtypeDecl (by complete_dom) pfx0 sfx0 hval hhead
        hstopGen hfr
      simpa [sym2peg, hhead] using hchild
  have hBase : ∀ (pt : PT) (sfx0 : List (Token × Locs)),
      validLptree cmlG pt ∧ treeHead pt = .nt (mkNT .nDtypeDecl) ∧
      (∀ n, (.nt (mkNT .nDtypeDecl) : Symbol Token Nonterminal) =
        .nt (mkNT n) ∧ sfx0 ≠ [] → (holHd sfx0).1 ∈ stoppers n) ∧
      realFringe pt = pY.map CompleteTK →
      ∃ eo, PegEval cmlPEG (pY ++ sfx0, sym2peg (.nt (mkNT .nDtypeDecl)))
        (.success sfx0 [pt] eo) := by
    intro pt sfx0 hprem
    obtain ⟨hval, hhead, hst, hfr⟩ := hprem
    have hrel : parsingRel pt (mkNd (mkNT .nTypeDec)
        [.leaf (.tok .datatypeT, l), y]) := by
      apply parsingRel_of_fringe_lt
      rw [hfringe, hpfx, hfr]
      simp only [List.length_map, List.length_cons]
      omega
    have hstopGen : sfx0 ≠ [] → (holHd sfx0).1 ∈ stoppers .nDtypeDecl :=
      fun hne => hst .nDtypeDecl ⟨rfl, hne⟩
    have hchild := complete_child_auto
      (mkNd (mkNT .nTypeDec) [.leaf (.tok .datatypeT, l), y])
      pt ih hrel .nDtypeDecl (by complete_dom) pY sfx0 hval hhead
      hstopGen hfr
    simpa [sym2peg, hhead] using hchild
  have hlin := peg_linfix_complete (SEP := .tok .andT)
    (C := (.nt (mkNT .nDtypeDecl) : Symbol Token Nonterminal))
    (P := .nDtypeDecls) (master := pY)
    ⟨hSEP, hCtriv, hfirst, hCstop, notPeg0_nDtypeDecl,
      not_nullable_DtypeDecl, (peg0_tokeq cmlPEG .andT).mp,
      by simpa using nullable_CONS_TOK cmlG .andT [], hRuleP, hGen, hBase⟩
  have hstopDtypeDecls : sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nDtypeDecls := by
    intro hne
    have h := hstop hne
    simp [stoppers] at h ⊢
    tauto
  have hLin := hlin pY y sfx
    ⟨⟨[], by simp⟩, hvalidy, hheady, hstopDtypeDecls,
      by simpa using hfry.symm⟩
  obtain ⟨eoLin, hLin⟩ := hLin
  have hLin' : PegEval cmlPEG (pY ++ sfx,
      pegLinfix (mkNT .nDtypeDecls) (pnt .nDtypeDecl) (tokeq .andT))
      (.success sfx [y] eoLin) := by
    simpa [sym2peg, pnt] using hLin
  have hTokDatatype : PegEval cmlPEG
      (((.datatypeT, l) :: (pY ++ sfx)), tokeq .datatypeT)
      (.success (pY ++ sfx) (mktokLf (.datatypeT, l)) none) :=
    pegEval_tokeq_self cmlPEG .datatypeT l (pY ++ sfx)
  have hSeq : PegEval cmlPEG (pfx ++ sfx, pegTypeDec)
      (.success sfx [mkNd (mkNT .nTypeDec)
        [.leaf (.tok .datatypeT, l), y]] eoLin) := by
    have hInput : pfx ++ sfx = (.datatypeT, l) :: (pY ++ sfx) := by
      rw [hpfx]
      simp
    rw [hInput, pegTypeDec_unfold]
    apply (peg_eval_seq_SOME cmlPEG
      (((.datatypeT, l) :: (pY ++ sfx))) (tokeq .datatypeT)
      (pegLinfix (mkNT .nDtypeDecls) (pnt .nDtypeDecl) (tokeq .andT))
      (fun l1 l2 => bindNT .nTypeDec (l1 ++ l2)) sfx
      [mkNd (mkNT .nTypeDec) [.leaf (.tok .datatypeT, l), y]] eoLin).mpr
    refine ⟨pY ++ sfx, mktokLf (.datatypeT, l), [y], none,
      hTokDatatype, hLin', ?_⟩
    simp [bindNT, bindNT0, mkNd, mktokLf]
  refine ⟨eoLin, ?_⟩
  apply peg_nt_of_rule cmlPEG_rules_nTypeDec
  exact hSeq

theorem complete_nDtypeDecl (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nDtypeDecl) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nDtypeDecl) subs))
    (pfx sfx : List (Token × Locs))
    (hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDtypeDecl)
    (hfringe : realFringe (mkNd (mkNT .nDtypeDecl) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nDtypeDecl) id)
      (.success sfx [mkNd (mkNT .nDtypeDecl) subs] eo) := by
  obtain ⟨hprodF, hchildren, hfrflat⟩ :=
    complete_node_parts hvalid hfringe cmlG_fapply_DtypeDecl
  have hprod : subs.map treeHead =
      [.nt (mkNT .nTypeName), .tok .equalsT,
        .nt (mkNT .nDtypeCons)] := by
    simpa using hprodF
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, _⟩ := hvalid
  obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
  obtain ⟨sp, xs2, rfl, hheadsp, hmap2⟩ := children_cons hmap1
  obtain ⟨y, zs, rfl, hheady, hmapzs⟩ := children_cons hmap2
  have hzs : zs = [] := children_nil hmapzs
  subst zs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hvalidy : validLptree cmlG y := hchildren y (by simp)
  have hfrEq : realFringe x ++ realFringe sp ++ realFringe y =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfrflat
  obtain ⟨pX, pRest, hpX, hfrx, hRest⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe x)
      (realFringe sp ++ realFringe y)
      (by simpa [List.append_assoc] using hfrEq.symm)
  obtain ⟨pTok, pY, hpRest, hfrsp, hfry⟩ :=
    map_eq_append_split CompleteTK pRest (realFringe sp) (realFringe y) hRest
  obtain ⟨l, rfl, hpTokeq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
  have hpfx : pfx = pX ++ ((.equalsT, l) :: pY) := by
    rw [hpX, hpRest, hpTokeq]
    simp
  let parent : PT := mkNd (mkNT .nDtypeDecl)
    [x, .leaf (.tok .equalsT, l), y]
  have hfrParent : realFringe parent = pfx.map CompleteTK := by
    dsimp [parent]
    simpa [realFringe_mkNd, List.append_assoc] using hfrEq
  have hfrPX : realFringe parent =
      realFringe x ++ (realFringe (.leaf (.tok .equalsT, l) : PT) ++
        realFringe y) := by
      dsimp [parent]
      simp [realFringe_mkNd]
  have hrelx : parsingRel x parent := by
    apply parsingRel_of_extra_right hfrPX
    intro hnil
    have hspne : realFringe (.leaf (.tok .equalsT, l) : PT) ≠ [] := by
      simp [realFringe]
    exact hspne (List.append_eq_nil_iff.mp hnil).1
  have hxRaw := complete_child_auto parent x ih hrelx .nTypeName
    (by complete_dom) pX ((.equalsT, l) :: (pY ++ sfx)) hvalidx
    (by simpa using hheadx) (fun _ => by simp [stoppers]) hfrx.symm
  obtain ⟨eoX, hxRaw⟩ := hxRaw
  have hxEval : PegEval cmlPEG (pX ++ ((.equalsT, l) :: (pY ++ sfx)),
      pnt .nTypeName) (.success ((.equalsT, l) :: (pY ++ sfx)) [x] eoX) := by
    simpa [pnt] using hxRaw
  have hTok : PegEval cmlPEG
      (((.equalsT, l) :: (pY ++ sfx)), tokeq .equalsT)
      (.success (pY ++ sfx) (mktokLf (.equalsT, l)) none) :=
    pegEval_tokeq_self cmlPEG .equalsT l (pY ++ sfx)
  have hSEP : ∀ n, (.tok .barT : Symbol Token Nonterminal) = .nt n →
      ∃ nn, n = mkNT nn ∧ (.nt (mkNT nn) id) ∈ Gexprs cmlPEG ∧
        stoppers nn = Set.univ := by
    intro n hn
    cases hn
  have hCtriv : ∀ n, (.nt (mkNT .nDconstructor) : Symbol Token Nonterminal) =
      .nt n → ∃ nn, n = mkNT nn := by
    intro n hn
    simp only [Symbol.nt.injEq] at hn
    exact ⟨.nDconstructor, hn.symm⟩
  have hfirst : ∀ t, t ∈ firstSet cmlG [.tok .barT] →
      t ∉ stoppers .nDtypeCons := by
    intro t ht hmem
    rw [firstSet_TOK, Set.mem_singleton_iff] at ht
    subst t
    simp [stoppers] at hmem
  have hCstop : ∀ n, (.nt (mkNT .nDconstructor) : Symbol Token Nonterminal) =
      .nt (mkNT n) →
      (∀ t, t ∈ firstSet cmlG [.tok .barT] → t ∈ stoppers n) ∧
      (∀ t, t ∈ stoppers .nDtypeCons → t ∈ stoppers n) := by
    intro n hn
    simp only [Symbol.nt.injEq, mkNT, Sum.inl.injEq] at hn
    subst n
    refine ⟨?_, ?_⟩
    · intro t ht
      rw [firstSet_TOK, Set.mem_singleton_iff] at ht
      subst t
      simp [stoppers, firstSet_nTyOp]
    · intro t ht
      simp [stoppers] at ht ⊢
      tauto
  have hRuleP : holFapply cmlG.rules (mkNT .nDtypeCons) =
      (fun rhs : List (Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nDtypeCons), .tok .barT,
          .nt (mkNT .nDconstructor)] ∨
        rhs = [.nt (mkNT .nDconstructor)]) := by
    rw [cmlG_fapply_DtypeCons]
    funext rhs
    exact propext (or_comm)
  have hGen : ∀ (pt : PT) (pfx0 sfx0 : List (Token × Locs)),
      pfx0.length < pY.length ∧
      (∀ n, treeHead pt = .nt (mkNT n) ∧ sfx0 ≠ [] →
        (holHd sfx0).1 ∈ stoppers n) ∧
      validLptree cmlG pt ∧
      treeHead pt ∈ ({.tok .barT,
        (.nt (mkNT .nDconstructor) : Symbol Token Nonterminal)} : Set _) ∧
      realFringe pt = pfx0.map CompleteTK →
      ∃ eo, PegEval cmlPEG (pfx0 ++ sfx0, sym2peg (treeHead pt))
        (.success sfx0 [pt] eo) := by
    intro pt pfx0 sfx0 hprem
    obtain ⟨hlen, hst, hval, hheadSet, hfr⟩ := hprem
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hheadSet
    rcases hheadSet with hheadTok | hheadNt
    · have hhead : treeHead pt = .tok .barT := hheadTok
      obtain ⟨loc, rfl, hpfx0⟩ := leaf_of_head_tok hhead hfr
      refine ⟨none, ?_⟩
      have hpe := pegEval_tokeq_self cmlPEG .barT loc sfx0
      simpa [sym2peg, treeHead, hpfx0, mktokLf, List.cons_append] using hpe
    · have hhead : treeHead pt = .nt (mkNT .nDconstructor) := hheadNt
      have hrel : parsingRel pt parent := by
        apply parsingRel_of_fringe_lt
        rw [hfringe, hpfx, hfr]
        simp only [List.length_map, List.length_append, List.length_cons]
        omega
      have hstopGen : sfx0 ≠ [] →
          (holHd sfx0).1 ∈ stoppers .nDconstructor :=
        fun hne => hst .nDconstructor ⟨hhead, hne⟩
      have hchild := complete_child_auto parent
        pt ih hrel .nDconstructor (by complete_dom) pfx0 sfx0 hval hhead
        hstopGen hfr
      simpa [sym2peg, hhead] using hchild
  have hBase : ∀ (pt : PT) (sfx0 : List (Token × Locs)),
      validLptree cmlG pt ∧ treeHead pt = .nt (mkNT .nDconstructor) ∧
      (∀ n, (.nt (mkNT .nDconstructor) : Symbol Token Nonterminal) =
        .nt (mkNT n) ∧ sfx0 ≠ [] → (holHd sfx0).1 ∈ stoppers n) ∧
      realFringe pt = pY.map CompleteTK →
      ∃ eo, PegEval cmlPEG (pY ++ sfx0, sym2peg (.nt (mkNT .nDconstructor)))
        (.success sfx0 [pt] eo) := by
    intro pt sfx0 hprem
    obtain ⟨hval, hhead, hst, hfr⟩ := hprem
    have hrel : parsingRel pt parent := by
      apply parsingRel_of_fringe_lt
      rw [hfringe, hpfx, hfr]
      simp only [List.length_map, List.length_append, List.length_cons]
      omega
    have hstopGen : sfx0 ≠ [] →
        (holHd sfx0).1 ∈ stoppers .nDconstructor :=
      fun hne => hst .nDconstructor ⟨rfl, hne⟩
    have hchild := complete_child_auto parent
      pt ih hrel .nDconstructor (by complete_dom) pY sfx0 hval hhead
      hstopGen hfr
    simpa [sym2peg, hhead] using hchild
  have hlin := peg_linfix_complete (SEP := .tok .barT)
    (C := (.nt (mkNT .nDconstructor) : Symbol Token Nonterminal))
    (P := .nDtypeCons) (master := pY)
    ⟨hSEP, hCtriv, hfirst, hCstop, notPeg0_nDconstructor,
      not_nullable_Dconstructor, (peg0_tokeq cmlPEG .barT).mp,
      by simpa using nullable_CONS_TOK cmlG .barT [], hRuleP, hGen, hBase⟩
  have hLin := hlin pY y sfx
    ⟨⟨[], by simp⟩, hvalidy, hheady, hstop, by simpa using hfry.symm⟩
  obtain ⟨eoLin, hLin⟩ := hLin
  have hLin' : PegEval cmlPEG (pY ++ sfx,
      pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT))
      (.success sfx [y] eoLin) := by
    simpa [sym2peg, pnt] using hLin
  have hLinSingle := peg_seql_single_success cmlPEG
    (pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT))
    id hLin'
  have hTokSeq := peg_seql_cons_success cmlPEG (tokeq .equalsT)
    [pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT)]
    id hTok hLinSingle
  have hAll := peg_seql_cons_success cmlPEG (pnt .nTypeName)
    [tokeq .equalsT,
      pegLinfix (mkNT .nDtypeCons) (pnt .nDconstructor) (tokeq .barT)]
    (bindNT .nDtypeDecl) hxEval hTokSeq
  have hInput : pfx ++ sfx = pX ++ ((.equalsT, l) :: (pY ++ sfx)) := by
    rw [hpfx]
    simp [List.append_assoc]
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule cmlPEG_rules_nDtypeDecl
  rw [hInput]
  simpa [bindNT, bindNT0, mkNd, mktokLf, List.append_assoc] using hAll

end Flapjack.CakeParser
