module

public import Flapjack.CakeParser.PegComplete.Completeness.Shapes

@[expose] public section

/-! Shared helpers for ordered-choice completeness cases of
`pegCompleteScript.sml`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem eval_tok_bind_leaf (N : Nonterminal) (P : Token → Bool)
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

theorem eval_pegf_tok_bind_leaf (N : Nonterminal) (P : Token → Bool)
    (tk : Token) (l : Locs) (sfx : List (Token × Locs))
    (hP : P tk = true) :
    PegEval cmlPEG ((tk, l) :: sfx,
      pegfCml (.tok P mktokLf) (bindNT N))
      (.success sfx [mkNd (mkNT N) [.leaf (.tok tk, l)]] none) := by
  have htok : PegEval cmlPEG ((tk, l) :: sfx, .tok P mktokLf)
      (.success sfx (mktokLf (tk, l)) none) :=
    (peg_eval_tok_SOME cmlPEG ((tk, l) :: sfx) P mktokLf sfx
      (mktokLf (tk, l)) none).mpr ⟨tk, l, hP, rfl, rfl, rfl⟩
  rw [peg_pegf_success_iff]
  exact ⟨mktokLf (tk, l), none, htok,
    by simp [bindNT, bindNT0, mkNd, mktokLf], rfl⟩

theorem eval_tokSymP_bind_leaf (P : MlString → Bool)
    (s : MlString) (l : Locs) (sfx : List (Token × Locs))
    (hP : P s = true) :
    PegEval cmlPEG ((.symbolT s, l) :: sfx, tokSymP P)
      (.success sfx (mktokLf (.symbolT s, l)) none) := by
  rw [tokSymP, peg_eval_tok_SOME]
  refine ⟨.symbolT s, l, ?_, rfl, rfl, rfl⟩
  simp [destSymbolT, hP]

theorem tokSymP_fail_of_false (P : MlString → Bool)
    {s : MlString} {l : Locs} {rest : List (Token × Locs)}
    (hP : P s = false) :
    ∃ fl fe, PegEval cmlPEG ((.symbolT s, l) :: rest, tokSymP P)
      (.failure fl fe) := by
  refine ⟨l, cmlPEG.tokFalse, ?_⟩
  rw [tokSymP, peg_eval_tok_NONE]
  refine Or.inl ⟨(.symbolT s, l), rest, rfl, rfl, rfl, ?_⟩
  simp [destSymbolT, hP]

theorem eval_pegf_tokSymP_bind_leaf (N : Nonterminal)
    (P : MlString → Bool) (s : MlString) (l : Locs)
    (sfx : List (Token × Locs)) (hP : P s = true) :
    PegEval cmlPEG ((.symbolT s, l) :: sfx,
      pegfCml (tokSymP P) (bindNT N))
      (.success sfx [mkNd (mkNT N) [.leaf (.tok (.symbolT s), l)]] none) := by
  have htok := eval_tokSymP_bind_leaf P s l sfx hP
  rw [peg_pegf_success_iff]
  exact ⟨mktokLf (.symbolT s, l), none, htok,
    by simp [bindNT, bindNT0, mkNd, mktokLf], rfl⟩

theorem pegf_tokSymP_fail_of_false (N : Nonterminal)
    (P : MlString → Bool) {s : MlString} {l : Locs}
    {rest : List (Token × Locs)} (hP : P s = false) :
    ∃ fl fe, PegEval cmlPEG ((.symbolT s, l) :: rest,
      pegfCml (tokSymP P) (bindNT N)) (.failure fl fe) := by
  obtain ⟨fl, fe, hf⟩ := tokSymP_fail_of_false P hP
  refine ⟨fl, fe, ?_⟩
  rw [peg_pegf_failure_iff]
  exact hf

theorem tok_bind_fail_pred (N : Nonterminal) (P : Token → Bool)
    {tk : Token} {l : Locs} {rest : List (Token × Locs)}
    (hP : P tk = false) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest,
      .tok P (fun t => bindNT N (mktokLf t))) (.failure fl fe) := by
  refine ⟨l, cmlPEG.tokFalse, ?_⟩
  rw [peg_eval_tok_NONE]
  exact Or.inl ⟨(tk, l), rest, rfl, rfl, rfl, hP⟩

theorem eval_pegf_tokeq_bind_leaf (N : Nonterminal)
    (tok : Token) (l : Locs) (sfx : List (Token × Locs)) :
    PegEval cmlPEG ((tok, l) :: sfx,
      pegfCml (tokeq tok) (bindNT N))
      (.success sfx [mkNd (mkNT N) [.leaf (.tok tok, l)]] none) := by
  have htok := pegEval_tokeq_self cmlPEG tok l sfx
  rw [peg_pegf_success_iff]
  exact ⟨mktokLf (tok, l), none, htok,
    by simp [bindNT, bindNT0, mkNd, mktokLf], rfl⟩

theorem pegf_tokeq_fail_of_ne (f : List CmlPT → List CmlPT)
    {t : Token} {tk : Token} {l : Locs} {rest : List (Token × Locs)}
    (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pegfCml (tokeq t) f)
      (.failure fl fe) := by
  obtain ⟨fl, fe, hf⟩ := tokeq_fail_ne (t := t) (tk := tk) (l := l)
    (rest := rest) hne
  exact ⟨fl, fe, (peg_pegf_failure_iff cmlPEG ((tk, l) :: rest)
    (tokeq t) f fl fe).mpr hf⟩

theorem mem_Gexprs_nUQTyOp : (.nt (mkNT .nUQTyOp) id) ∈ Gexprs cmlPEG := by
  let rule : CmlRule :=
    pegfCml (choicelCml [pnt .nUQTyOp, .tok isLongidT mktokLf])
      (bindNT .nTyOp)
  have hlook : cmlPEG.rules.lookup (mkNT .nTyOp) = some rule := by
    simpa [rule, nTyOpRule_unfold] using cmlPEG_rules_nTyOp
  have hrule : rule ∈ holFrange cmlPEG.rules :=
    (inFrangeFlookup cmlPEG.rules rule).mpr ⟨mkNT .nTyOp, hlook⟩
  have hsub : (.nt (mkNT .nUQTyOp) id) ∈ subexprs rule := by
    simp [rule, subexprs, choicelCml, pegfCml, pnt]
  rw [Gexprs]
  exact Set.mem_sUnion.2
    ⟨subexprs rule, Set.mem_image_of_mem subexprs
      (Set.mem_insert_of_mem _ hrule), hsub⟩

theorem mem_Gexprs_of_lookup_subexprs {N : Nonterminal}
    {rule e : CmlRule}
    (hlook : cmlPEG.rules.lookup (mkNT N) = some rule)
    (hsub : e ∈ subexprs rule) :
    e ∈ Gexprs cmlPEG := by
  have hrule : rule ∈ holFrange cmlPEG.rules :=
    (inFrangeFlookup cmlPEG.rules rule).mpr ⟨mkNT N, hlook⟩
  rw [Gexprs]
  exact Set.mem_sUnion.2
    ⟨subexprs rule, Set.mem_image_of_mem subexprs
      (Set.mem_insert_of_mem _ hrule), hsub⟩

theorem pnt_fail_of_notin {N : Nonterminal} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT N)])
    (hnotPeg0 : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmem : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt N) (.failure fl fe) := by
  have h := nt_failure_of_notin N hnotPeg0 hmem ((tk, l) :: rest) (by
    intro _
    simpa [holHd] using hnot)
  obtain ⟨fl, fe, hf⟩ := h
  exact ⟨fl, fe, by simpa [pnt] using hf⟩

theorem pegf_pnt_fail_of_notin {N : Nonterminal} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (f : List CmlPT → List CmlPT)
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT N)])
    (hnotPeg0 : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmem : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG
      ((tk, l) :: rest, pegfCml (pnt N) f) (.failure fl fe) := by
  obtain ⟨fl, fe, hf⟩ := pnt_fail_of_notin hnot hnotPeg0 hmem
  refine ⟨fl, fe, ?_⟩
  rw [peg_pegf_failure_iff]
  exact hf

theorem seql_pnt_fail_of_notin {N : Nonterminal} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (tl : List CmlRule)
    (f : List CmlPT → List CmlPT)
    (hnot : tk ∉ firstSet cmlG [.nt (mkNT N)])
    (hnotPeg0 : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmem : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, seqlCml (pnt N :: tl) f)
      (.failure fl fe) := by
  obtain ⟨fl, fe, hf⟩ := pnt_fail_of_notin (N := N) (l := l) (rest := rest)
    hnot hnotPeg0 hmem
  exact ⟨fl, fe, peg_seql_cons_failure_of_head cmlPEG (pnt N) tl f hf⟩

/-- Wrap a chosen alternative inside an ordered choice under `pegf`. -/
theorem pegf_choicel_alt_success {N : Nonterminal}
    {pre suffix : List CmlRule} {a : CmlRule}
    {i0 i : List (Token × Locs)} {r : List CmlPT}
    {eo : Option (Locs × List HolChar)}
    (hpre : ∀ b ∈ pre, ∃ fl fe, PegEval cmlPEG (i0, b) (.failure fl fe))
    (ha : PegEval cmlPEG (i0, a) (.success i r eo)) :
    PegEval cmlPEG (i0,
        pegfCml (choicelCml (pre ++ a :: suffix)) (bindNT N))
      (.success i [mkNd (mkNT N) r] none) := by
  obtain ⟨eoC, hC⟩ := peg_choicel_prefix_success cmlPEG pre a suffix hpre ha
  rw [peg_pegf_success_iff]
  exact ⟨r, eoC, hC, by simp [bindNT, bindNT0, mkNd, mkNT], rfl⟩

/-- A production starting with a literal token forces the prefix to start with
    that token. -/
theorem pfx_cons_of_prod_tok {N : Nonterminal} {subs : List PT}
    {tok : Token} {rest : List (Symbol Token Nonterminal)}
    {pfx : List (Token × Locs)}
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = .tok tok :: rest) :
    ∃ l rest', pfx = (tok, l) :: rest' := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨sp, xs, rfl, hheadsp, hmap⟩ := children_cons hprod
  have hfrEq : realFringe sp ++ (xs.map realFringe).flatten =
      pfx.map CompleteTK := by
    simpa [List.append_assoc] using hfringe
  obtain ⟨p1, p2, hp1, hfrsp, hRest⟩ :=
    map_eq_append_split CompleteTK pfx (realFringe sp)
      ((xs.map realFringe).flatten) hfrEq.symm
  obtain ⟨l, rfl, hp1eq⟩ := leaf_of_head_tok hheadsp hfrsp.symm
  exact ⟨l, p2, by
    rw [hp1, hp1eq]
    simp⟩

/-- A production starting with a single nonterminal child forces the prefix to
    start with a token in that child's first set. -/
theorem pfx_cons_of_single_nt {N X : Nonterminal} {subs : List PT}
    {pfx : List (Token × Locs)}
    (hvalid : validLptree cmlG (mkNd (mkNT N) subs))
    (hfringe : realFringe (mkNd (mkNT N) subs) = pfx.map CompleteTK)
    (hprod : subs.map treeHead = [.nt (mkNT X)])
    (hnotNull : ¬ nullable cmlG [.nt (mkNT X)]) :
    ∃ (tk : Token) (l : Locs) (tl : List (Token × Locs)),
      pfx = (tk, l) :: tl ∧ tk ∈ firstSet cmlG [.nt (mkNT X)] := by
  rw [validLptree_mkNd] at hvalid
  obtain ⟨⟨_, _, _⟩, hchildren⟩ := hvalid
  rw [realFringe_mkNd] at hfringe
  obtain ⟨x, xs, rfl, hheadx, hmap1⟩ := children_cons hprod
  have hxs : xs = [] := children_nil hmap1
  subst hxs
  have hvalidx : validLptree cmlG x := hchildren x (by simp)
  have hfringex : realFringe x = pfx.map CompleteTK := by
    simpa using hfringe
  have hpos : 0 < pfx.length := by
    have h := rfringe_length_not_nullable cmlG (.nt (mkNT X)) x
      hnotNull (by simpa using hheadx) hvalidx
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
    have hfirst : tk ∈ firstSet cmlG [.nt (mkNT X)] := by
      have h := rfirstSet_nonempty_fringe x tk l (tl.map CompleteTK)
        cmlG ⟨hfrCons, hvalidx⟩
      rwa [hheadx] at h
    exact ⟨tk, l, tl, rfl, hfirst⟩

theorem choicel_succ_first {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (a : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    {i0 i : List (α × Locs)} {r : List δ} {eo : Option (Locs × ε)}
    (h : PegEval G (i0, a) (.success i r eo)) :
    ∃ eo', PegEval G (i0, choicelCml (a :: t)) (.success i r eo') :=
  peg_choicel_cons_exists_success G a t h

theorem choicel_succ_second {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (a b : PegSym α β (List δ) ε) {i0 i : List (α × Locs)}
    {r : List δ} {eo : Option (Locs × ε)}
    (hf : ∃ fl fe, PegEval G (i0, a) (.failure fl fe))
    (hb : PegEval G (i0, b) (.success i r eo)) :
    ∃ eo', PegEval G (i0, choicelCml [a, b]) (.success i r eo') := by
  have htail : ∃ eo', PegEval G (i0, choicelCml [b]) (.success i r eo') := by
    refine ⟨eo, ?_⟩
    exact (peg_choicel_cons_success_iff G i0 b [] i r eo).mpr (Or.inl hb)
  obtain ⟨fl, fe, hf⟩ := hf
  exact peg_choicel_cons_exists_success_of_fail G a [b] hf htail

end Flapjack.CakeParser
