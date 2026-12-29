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
