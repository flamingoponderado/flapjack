module

public import Flapjack.CakeParser.PegComplete.Completeness.Basic

@[expose] public section

/-! Token-headed completeness cases for `completeness` in
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString Flapjack.CakeParser.Grammar

private theorem eval_pegf_tok_leaf
    (N : Nonterminal) (P : Token → Bool)
    (tk : Token) (l : Locs) (sfx : List (Token × Locs))
    (hP : P tk = true) :
    PegEval cmlPEG ((tk, l) :: sfx,
      pegfCml (.tok P mktokLf) (bindNT N))
      (.success sfx [mkNd (mkNT N) [.leaf (.tok tk, l)]] none) := by
  rw [pegfCml]
  apply (peg_eval_seq_SOME cmlPEG ((tk, l) :: sfx) (.tok P mktokLf)
    (.empty []) (fun l1 _ => bindNT N l1) sfx _ none).mpr
  refine ⟨sfx, mktokLf (tk, l), [], none, ?_, ?_, ?_⟩
  · exact (peg_eval_tok_SOME cmlPEG ((tk, l) :: sfx) P mktokLf sfx
      (mktokLf (tk, l)) none).mpr ⟨tk, l, hP, rfl, rfl, rfl⟩
  · exact (peg_eval_empty cmlPEG sfx [] (.success sfx [] none)).mpr rfl
  · simp [mktokLf, bindNT, bindNT0, mkNd]

private theorem eval_tok_leaf_bind
    (N : Nonterminal) (P : Token → Bool)
    (tk : Token) (l : Locs) (sfx : List (Token × Locs))
    (hP : P tk = true) :
    PegEval cmlPEG ((tk, l) :: sfx,
      .tok P (fun t => bindNT N (mktokLf t)))
      (.success sfx [mkNd (mkNT N) [.leaf (.tok tk, l)]] none) := by
  apply (peg_eval_tok_SOME cmlPEG ((tk, l) :: sfx) P
    (fun t => bindNT N (mktokLf t)) sfx
    [mkNd (mkNT N) [.leaf (.tok tk, l)]] none).mpr
  refine ⟨tk, l, hP, rfl, ?_, rfl⟩
  simp [mktokLf, bindNT, bindNT0, mkNd]

private theorem cmlG_lookup_UQTyOp :
    cmlG.rules.lookup (mkNT .nUQTyOp) = some (fun r =>
      (∃ m, r = [Symbol.tok (.alphaT m)]) ∨
      (∃ m, r = [Symbol.tok (.symbolT m)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nUQTyOp (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nUQTyOp) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nUQTyOp) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nUQTyOp)
    (hfringe : realFringe (mkNd (mkNT .nUQTyOp) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nUQTyOp) id)
      (.success sfx [mkNd (mkNT .nUQTyOp) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_UQTyOp, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  rcases hprod with ⟨m, hm⟩ | ⟨m, hm⟩
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hm
    have hfrx : realFringe x = pfx.map CompleteTK := by
      simpa using hfringe
    cases x with
    | leaf p =>
      obtain ⟨sym, loc⟩ := p
      simp only [treeHead] at hheadx
      subst hheadx
      have hpfx : pfx = [((.alphaT m), loc)] := by
        apply map_CompleteTK_eq_singleton
        simpa [realFringe] using hfrx.symm
      subst hpfx
      refine ⟨none, ?_⟩
      apply peg_nt_of_rule cmlPEG_rules_nUQTyOp
      have hP : isAlphaSym (.alphaT m) = true := by
        simp [isAlphaSym]
      simpa using eval_pegf_tok_leaf .nUQTyOp isAlphaSym
        (.alphaT m) loc sfx hP
    | node p children =>
      simp [treeHead] at hheadx
  · obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hm
    have hfrx : realFringe x = pfx.map CompleteTK := by
      simpa using hfringe
    cases x with
    | leaf p =>
      obtain ⟨sym, loc⟩ := p
      simp only [treeHead] at hheadx
      subst hheadx
      have hpfx : pfx = [((.symbolT m), loc)] := by
        apply map_CompleteTK_eq_singleton
        simpa [realFringe] using hfrx.symm
      subst hpfx
      refine ⟨none, ?_⟩
      apply peg_nt_of_rule cmlPEG_rules_nUQTyOp
      have hP : isAlphaSym (.symbolT m) = true := by
        simp [isAlphaSym]
      simpa using eval_pegf_tok_leaf .nUQTyOp isAlphaSym
        (.symbolT m) loc sfx hP
    | node p children =>
      simp [treeHead] at hheadx

private theorem cmlG_lookup_TyvarN :
    cmlG.rules.lookup (mkNT .nTyvarN) = some (fun rhs =>
      ∃ m, rhs = [Symbol.tok (.tyvarT m)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nTyvarN (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nTyvarN) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nTyvarN) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTyvarN)
    (hfringe : realFringe (mkNd (mkNT .nTyvarN) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nTyvarN) id)
      (.success sfx [mkNd (mkNT .nTyvarN) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_TyvarN, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  obtain ⟨m, hm⟩ := hprod
  obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hm
  have hfrx : realFringe x = pfx.map CompleteTK := by
    simpa using hfringe
  cases x with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    simp only [treeHead] at hheadx
    subst hheadx
    have hpfx : pfx = [(.tyvarT m, loc)] := by
      apply map_CompleteTK_eq_singleton
      simpa [realFringe] using hfrx.symm
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nTyvarN
    have hP : isTyvarT (.tyvarT m) = true := by
      simp [isTyvarT]
    simpa using eval_pegf_tok_leaf .nTyvarN isTyvarT
      (.tyvarT m) loc sfx hP
  | node p children =>
    simp [treeHead] at hheadx

private theorem cmlG_lookup_UQConstructorName :
    cmlG.rules.lookup (mkNT .nUQConstructorName) = some (fun r =>
      ∃ s, s ≠ ofString "" ∧ isUpperChar (strsub s 0) = true ∧
        r = [Symbol.tok (.alphaT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nUQConstructorName (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nUQConstructorName) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nUQConstructorName) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nUQConstructorName)
    (hfringe : realFringe (mkNd (mkNT .nUQConstructorName) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx,
      .nt (mkNT .nUQConstructorName) id)
      (.success sfx [mkNd (mkNT .nUQConstructorName) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_UQConstructorName, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  obtain ⟨s, hne, hup, hm⟩ := hprod
  obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hm
  have hfrx : realFringe x = pfx.map CompleteTK := by
    simpa using hfringe
  cases x with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    simp only [treeHead] at hheadx
    subst hheadx
    have hpfx : pfx = [((.alphaT s), loc)] := by
      apply map_CompleteTK_eq_singleton
      simpa [realFringe] using hfrx.symm
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nUQConstructorName
    rw [pegUQConstructorName_unfold]
    apply eval_tok_leaf_bind .nUQConstructorName _ (.alphaT s) loc sfx
    simp [destAlphaT, hne, hup]
  | node p children =>
    simp [treeHead] at hheadx

private theorem cmlG_lookup_StructName :
    cmlG.rules.lookup (mkNT .nStructName) = some (fun rhs =>
      ∃ s, s ≠ ofString "" ∧ rhs = [Symbol.tok (.alphaT s)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nStructName (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nStructName) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nStructName) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nStructName)
    (hfringe : realFringe (mkNd (mkNT .nStructName) subs) =
      pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nStructName) id)
      (.success sfx [mkNd (mkNT .nStructName) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_StructName, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  obtain ⟨s, hne, hm⟩ := hprod
  obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hm
  have hfrx : realFringe x = pfx.map CompleteTK := by
    simpa using hfringe
  cases x with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    simp only [treeHead] at hheadx
    subst hheadx
    have hpfx : pfx = [((.alphaT s), loc)] := by
      apply map_CompleteTK_eq_singleton
      simpa [realFringe] using hfrx.symm
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nStructName
    rw [pegStructName_unfold]
    apply eval_tok_leaf_bind .nStructName _ (.alphaT s) loc sfx
    simp [destAlphaT, hne]
  | node p children =>
    simp [treeHead] at hheadx

private theorem single_token_leaf {subs : List PT} {pfx : List (Token × Locs)}
    {tk : Token} (hprod : subs.map treeHead = [Symbol.tok tk])
    (hfringe : (subs.map realFringe).flatten = pfx.map CompleteTK) :
    ∃ l, subs = [.leaf (.tok tk, l)] ∧ pfx = [(tk, l)] := by
  obtain ⟨x, rfl, hheadx⟩ := List.map_eq_singleton_iff.mp hprod
  have hfrx : realFringe x = pfx.map CompleteTK := by
    simpa using hfringe
  cases x with
  | leaf p =>
    obtain ⟨sym, loc⟩ := p
    simp only [treeHead] at hheadx
    subst hheadx
    refine ⟨loc, rfl, ?_⟩
    apply map_CompleteTK_eq_singleton
    simpa [realFringe] using hfrx.symm
  | node p children =>
    simp [treeHead] at hheadx

private theorem eval_pegf_of_success {α β δ ε : Type}
    {G : Peg α β (List δ) ε} {sym : PegSym α β (List δ) ε}
    {f : List δ → List δ} {i0 i : List (α × Locs)} {r : List δ}
    {eo : Option (Locs × ε)}
    (h : PegEval G (i0, sym) (.success i r eo)) :
    PegEval G (i0, pegfCml sym f) (.success i (f r) none) := by
  rw [pegfCml]
  apply (peg_eval_seq_SOME G i0 sym (.empty [])
    (fun l1 _ => f l1) i (f r) none).mpr
  exact ⟨i, r, [], eo, h,
    (peg_eval_empty G i [] (.success i [] none)).mpr rfl, rfl⟩

private theorem eval_tokSymP_sym (P : MlString → Bool) (s : MlString)
    (l : Locs) (sfx : List (Token × Locs)) (hP : P s = true) :
    PegEval cmlPEG (((.symbolT s), l) :: sfx, tokSymP P)
      (.success sfx (mktokLf (.symbolT s, l)) none) := by
  rw [tokSymP]
  apply (peg_eval_tok_SOME cmlPEG ((.symbolT s, l) :: sfx) _ mktokLf
    sfx (mktokLf (.symbolT s, l)) none).mpr
  refine ⟨.symbolT s, l, ?_, rfl, rfl, rfl⟩
  simp [destSymbolT, hP]

private theorem tokeq_failure_of_ne {t tk : Token} (hne : tk ≠ t)
    (l : Locs) (rest : List (Token × Locs)) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, tokeq t) (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse,
    pegEval_tokeq_failure_ne (G := cmlPEG) t (tk := tk) (l := l)
      (rest := rest) hne⟩

private theorem eval_pegf_tokChoicel
    (N : Nonterminal) (alts : List CmlRule)
    (tk : Token) (l : Locs) (sfx : List (Token × Locs))
    (hch : ∃ eo, PegEval cmlPEG ((tk, l) :: sfx, choicelCml alts)
      (.success sfx (mktokLf (tk, l)) eo)) :
    PegEval cmlPEG ((tk, l) :: sfx,
      pegfCml (choicelCml alts) (bindNT N))
      (.success sfx [mkNd (mkNT N) [.leaf (.tok tk, l)]] none) := by
  obtain ⟨_, hch⟩ := hch
  have hpegf := eval_pegf_of_success (f := bindNT N) hch
  simpa [bindNT, bindNT0, mkNd, mktokLf] using hpegf

private theorem cmlG_lookup_CompOps :
    cmlG.rules.lookup (mkNT .nCompOps) = some (fun r =>
      r = [Symbol.tok (.alphaT (ofString "o"))] ∨
      r = [Symbol.tok (.symbolT (ofString ":="))]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nCompOps (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nCompOps) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nCompOps) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nCompOps)
    (hfringe : realFringe (mkNd (mkNT .nCompOps) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nCompOps) id)
      (.success sfx [mkNd (mkNT .nCompOps) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_CompOps, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  rcases hprod with hm | hm
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nCompOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.alphaT (ofString "o")), l) :: sfx,
          choicelCml [tokeq (.symbolT (ofString ":=")),
            tokeq (.alphaT (ofString "o"))])
        (.success sfx (mktokLf ((.alphaT (ofString "o")), l)) eo) := by
      apply peg_choicel_prefix_success cmlPEG
        [tokeq (.symbolT (ofString ":="))] (tokeq (.alphaT (ofString "o"))) []
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact tokeq_failure_of_ne
          (t := .symbolT (ofString ":=")) (tk := .alphaT (ofString "o"))
          (by simp) l sfx
      · exact pegEval_tokeq_self cmlPEG (.alphaT (ofString "o")) l sfx
    simpa using eval_pegf_tokChoicel .nCompOps _ (.alphaT (ofString "o"))
      l sfx hch
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nCompOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.symbolT (ofString ":=")), l) :: sfx,
          choicelCml [tokeq (.symbolT (ofString ":=")),
            tokeq (.alphaT (ofString "o"))])
        (.success sfx (mktokLf ((.symbolT (ofString ":=")), l)) eo) :=
      peg_choicel_cons_exists_success cmlPEG
        (tokeq (.symbolT (ofString ":="))) [tokeq (.alphaT (ofString "o"))]
        (pegEval_tokeq_self cmlPEG (.symbolT (ofString ":=")) l sfx)
    simpa using eval_pegf_tokChoicel .nCompOps _ (.symbolT (ofString ":="))
      l sfx hch

private theorem tokSymP_failure_of_not_symbol (P : MlString → Bool)
    {tk : Token} (h : ∀ s, tk ≠ .symbolT s)
    (l : Locs) (rest : List (Token × Locs)) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, tokSymP P) (.failure fl fe) := by
  refine ⟨l, cmlPEG.tokFalse, ?_⟩
  rw [tokSymP]
  apply peg_tok_failure_of_false cmlPEG (f := mktokLf)
  have hd : destSymbolT tk = none := (destSymbolT_none tk).mpr h
  simp [hd]

private theorem cmlG_lookup_AddOps :
    cmlG.rules.lookup (mkNT .nAddOps) = some (fun r =>
      (∃ s, validAddSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nAddOps (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nAddOps) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nAddOps) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nAddOps)
    (hfringe : realFringe (mkNd (mkNT .nAddOps) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nAddOps) id)
      (.success sfx [mkNd (mkNT .nAddOps) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_AddOps, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  obtain ⟨s, hvalidSym, hm⟩ := hprod
  obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
  subst hpfx
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule cmlPEG_rules_nAddOps
  have htok := eval_tokSymP_sym
    (fun s => validAddSym (MlString.explode s)) s l sfx hvalidSym
  have hpegf := eval_pegf_of_success (f := bindNT .nAddOps) htok
  simpa [bindNT, bindNT0, mkNd, mktokLf] using hpegf

private theorem cmlG_lookup_ListOps :
    cmlG.rules.lookup (mkNT .nListOps) = some (fun r =>
      (∃ s, validListSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nListOps (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nListOps) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nListOps) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nListOps)
    (hfringe : realFringe (mkNd (mkNT .nListOps) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nListOps) id)
      (.success sfx [mkNd (mkNT .nListOps) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_ListOps, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  obtain ⟨s, hvalidSym, hm⟩ := hprod
  obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
  subst hpfx
  refine ⟨none, ?_⟩
  apply peg_nt_of_rule cmlPEG_rules_nListOps
  have htok := eval_tokSymP_sym
    (fun s => validListSym (MlString.explode s)) s l sfx hvalidSym
  have hpegf := eval_pegf_of_success (f := bindNT .nListOps) htok
  simpa [bindNT, bindNT0, mkNd, mktokLf] using hpegf

private theorem cmlG_lookup_RelOps :
    cmlG.rules.lookup (mkNT .nRelOps) = some (fun r =>
      (∃ s, validRelSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)]) ∨
      r = [Symbol.tok .equalsT]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nRelOps (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nRelOps) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nRelOps) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nRelOps)
    (hfringe : realFringe (mkNd (mkNT .nRelOps) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nRelOps) id)
      (.success sfx [mkNd (mkNT .nRelOps) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_RelOps, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  rcases hprod with ⟨s, hvalidSym, hm⟩ | hm
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nRelOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.symbolT s), l) :: sfx,
          choicelCml [tokeq .equalsT,
            tokSymP (fun s => validRelSym (MlString.explode s))])
        (.success sfx (mktokLf ((.symbolT s), l)) eo) := by
      apply peg_choicel_prefix_success cmlPEG [tokeq .equalsT]
        (tokSymP (fun s => validRelSym (MlString.explode s))) []
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact tokeq_failure_of_ne (t := .equalsT) (tk := .symbolT s)
          (by simp) l sfx
      · exact eval_tokSymP_sym (fun s => validRelSym (MlString.explode s))
          s l sfx hvalidSym
    simpa using eval_pegf_tokChoicel .nRelOps
      [tokeq .equalsT, tokSymP (fun s => validRelSym (MlString.explode s))]
      (.symbolT s) l sfx hch
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nRelOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.equalsT), l) :: sfx,
          choicelCml [tokeq .equalsT,
            tokSymP (fun s => validRelSym (MlString.explode s))])
        (.success sfx (mktokLf ((.equalsT), l)) eo) :=
      peg_choicel_cons_exists_success cmlPEG (tokeq .equalsT)
        [tokSymP (fun s => validRelSym (MlString.explode s))]
        (pegEval_tokeq_self cmlPEG .equalsT l sfx)
    simpa using eval_pegf_tokChoicel .nRelOps
      [tokeq .equalsT, tokSymP (fun s => validRelSym (MlString.explode s))]
      .equalsT l sfx hch

private theorem cmlG_lookup_MultOps :
    cmlG.rules.lookup (mkNT .nMultOps) = some (fun r =>
      r = [Symbol.tok (.alphaT (ofString "div"))] ∨
      r = [Symbol.tok (.alphaT (ofString "mod"))] ∨
      r = [Symbol.tok .starT] ∨
      (∃ s, validMultSym (MlString.explode s) = true ∧
        r = [Symbol.tok (.symbolT s)])) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

theorem complete_nMultOps (subs : List PT)
    (ih : CompleteBelow (mkNd (mkNT .nMultOps) subs))
    (hvalid : validLptree cmlG (mkNd (mkNT .nMultOps) subs))
    (pfx sfx : List (Token × Locs))
    (_hstop : sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nMultOps)
    (hfringe : realFringe (mkNd (mkNT .nMultOps) subs) = pfx.map CompleteTK) :
    ∃ eo, PegEval cmlPEG (pfx ++ sfx, .nt (mkNT .nMultOps) id)
      (.success sfx [mkNd (mkNT .nMultOps) subs] eo) := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨prods, hlook, hprod⟩, hchildren⟩ := hvalid
  rw [cmlG_lookup_MultOps, Option.some.injEq] at hlook
  rw [← hlook] at hprod
  rw [realFringe_mkNd] at hfringe
  rcases hprod with hm | hm | hm | ⟨s, hvalidSym, hm⟩
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nMultOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.alphaT (ofString "div")), l) :: sfx,
          choicelCml [tokSymP (fun s => validMultSym (MlString.explode s)),
            tokeq .starT, tokeq (.alphaT (ofString "mod")),
            tokeq (.alphaT (ofString "div"))])
        (.success sfx (mktokLf ((.alphaT (ofString "div")), l)) eo) := by
      apply peg_choicel_prefix_success cmlPEG
        [tokSymP (fun s => validMultSym (MlString.explode s)),
          tokeq .starT, tokeq (.alphaT (ofString "mod"))]
        (tokeq (.alphaT (ofString "div"))) []
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact tokSymP_failure_of_not_symbol _
            (by intro s
                simp) l sfx
        · exact tokeq_failure_of_ne (t := .starT)
            (tk := .alphaT (ofString "div")) (by decide) l sfx
        · exact tokeq_failure_of_ne (t := .alphaT (ofString "mod"))
            (tk := .alphaT (ofString "div")) (by decide) l sfx
      · exact pegEval_tokeq_self cmlPEG (.alphaT (ofString "div")) l sfx
    simpa using eval_pegf_tokChoicel .nMultOps _
      (.alphaT (ofString "div")) l sfx hch
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nMultOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.alphaT (ofString "mod")), l) :: sfx,
          choicelCml [tokSymP (fun s => validMultSym (MlString.explode s)),
            tokeq .starT, tokeq (.alphaT (ofString "mod")),
            tokeq (.alphaT (ofString "div"))])
        (.success sfx (mktokLf ((.alphaT (ofString "mod")), l)) eo) := by
      apply peg_choicel_prefix_success cmlPEG
        [tokSymP (fun s => validMultSym (MlString.explode s)), tokeq .starT]
        (tokeq (.alphaT (ofString "mod")))
        [tokeq (.alphaT (ofString "div"))]
      · intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        · exact tokSymP_failure_of_not_symbol _
            (by intro s
                simp) l sfx
        · exact tokeq_failure_of_ne (t := .starT)
            (tk := .alphaT (ofString "mod")) (by decide) l sfx
      · exact pegEval_tokeq_self cmlPEG (.alphaT (ofString "mod")) l sfx
    simpa using eval_pegf_tokChoicel .nMultOps _
      (.alphaT (ofString "mod")) l sfx hch
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nMultOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.starT), l) :: sfx,
          choicelCml [tokSymP (fun s => validMultSym (MlString.explode s)),
            tokeq .starT, tokeq (.alphaT (ofString "mod")),
            tokeq (.alphaT (ofString "div"))])
        (.success sfx (mktokLf ((.starT), l)) eo) := by
      apply peg_choicel_prefix_success cmlPEG
        [tokSymP (fun s => validMultSym (MlString.explode s))]
        (tokeq .starT)
        [tokeq (.alphaT (ofString "mod")), tokeq (.alphaT (ofString "div"))]
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        exact tokSymP_failure_of_not_symbol _
          (by intro s
              simp) l sfx
      · exact pegEval_tokeq_self cmlPEG .starT l sfx
    simpa using eval_pegf_tokChoicel .nMultOps _ .starT l sfx hch
  · obtain ⟨l, rfl, hpfx⟩ := single_token_leaf hm hfringe
    subst hpfx
    refine ⟨none, ?_⟩
    apply peg_nt_of_rule cmlPEG_rules_nMultOps
    have hch : ∃ eo, PegEval cmlPEG
        (((.symbolT s), l) :: sfx,
          choicelCml [tokSymP (fun s => validMultSym (MlString.explode s)),
            tokeq .starT, tokeq (.alphaT (ofString "mod")),
            tokeq (.alphaT (ofString "div"))])
        (.success sfx (mktokLf ((.symbolT s), l)) eo) :=
      peg_choicel_cons_exists_success cmlPEG
        (tokSymP (fun s => validMultSym (MlString.explode s)))
        [tokeq .starT, tokeq (.alphaT (ofString "mod")),
          tokeq (.alphaT (ofString "div"))]
        (eval_tokSymP_sym (fun s => validMultSym (MlString.explode s))
          s l sfx hvalidSym)
    simpa using eval_pegf_tokChoicel .nMultOps _ (.symbolT s) l sfx hch

end Flapjack.CakeParser
