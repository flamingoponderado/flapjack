module

public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Counterpart for the pattern nonterminal helpers of the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

The rule-table lookups for `nPbase`, `nPapp` and `nPcons` are private here;
the main exported result is `pattern_nV_nCons`, which lifts a successful `nV`
parse to a successful `nPcons` parse when the remaining input starts with a
token outside `nPcons`'s stop set.  The token-discrimination lemmas spell out
HOL's `simp`/`gvs` token case splits for `nConstructorName` and
`nUQConstructorName`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs
private abbrev PSym := PegSym Token Nonterminal (List PT) (List HolChar)

private noncomputable def nPbaseRule : PSym :=
  pegfCml
    (choicelCml [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
        .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
        tokeq .underbarT,
        seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList), tokeq .rbrackT] id,
        seqlCml [tokeq .opT, pnt .nOpID] id])
    (bindNT .nPbase)

private theorem cmlPEG_rules_nPbase :
    cmlPEG.rules.lookup (mkNT .nPbase) = some nPbaseRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPbaseRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

private noncomputable def nPappFirstAlt : PSym :=
  seqlCml [pnt .nConstructorName, .rpt (pnt .nPbase) List.flatten]
    (fun pts => if pts.length = 1 then bindNT .nPapp (bindNT .nPbase pts)
      else match pts with
        | [] => []
        | [_] => []
        | _ => ptPapply pts)

private noncomputable def nPappRule : PSym :=
  choicelCml [nPappFirstAlt, pegfCml (pnt .nPbase) (bindNT .nPapp)]

private theorem cmlPEG_rules_nPapp :
    cmlPEG.rules.lookup (mkNT .nPapp) = some nPappRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPappRule, nPappFirstAlt]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]
  rfl

private noncomputable def nPconsRule : PSym :=
  seqlCml [pnt .nPapp,
      tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)]
    (bindNT .nPcons)

private theorem cmlPEG_rules_nPcons :
    cmlPEG.rules.lookup (mkNT .nPcons) = some nPconsRule := by
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty,
    nPconsRule]
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL]

private theorem nV_head_token (i i' : List (Token × Locs)) (r : List PT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i, .nt (mkNT .nV) id) (.success i' r eo)) :
    ∃ tk rest, i = tk :: rest ∧
      ((∃ s, tk.1 = .alphaT s ∧ isUpperChar (strsub s 0) = false) ∨
        ∃ s, tk.1 = .symbolT s) := by
  rw [peg_eval_NT] at h
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := h
  rw [cmlPEG_rules_nV] at hlook
  obtain rfl := Option.some.inj hlook
  rw [resultmap_id] at hr
  subst hr
  rw [pegV] at hpe
  obtain ⟨a, ha, i1, r1, eo1, hb⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · rw [peg_eval_tok_SOME] at hb
    obtain ⟨hh, ll, hP, hi0, -, -⟩ := hb
    have hP' : (destAlphaT hh).bind (fun s =>
        if s ∉ ({ofString "before", ofString "div", ofString "mod", ofString "o"} : Set _) ∧
          s ≠ ofString "" ∧ !isUpperChar (strsub s 0) then some () else none) =
        some () := by simpa using hP
    obtain ⟨s, hs⟩ := destAlphaT_bind_some hh _ hP'
    rw [hs] at hP'
    simp [destAlphaT] at hP'
    have hlow : isUpperChar (strsub s 0) = false := by tauto
    exact ⟨(hh, ll), i1, hi0, Or.inl ⟨s, hs, hlow⟩⟩
  · obtain ⟨i2, r2, eo2, hb'⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hb
    rw [tokSymP, peg_eval_tok_SOME] at hb'
    obtain ⟨hh, ll, hP, hi0, -, -⟩ := hb'
    have hP' : (destSymbolT hh).bind (fun s =>
        if Grammar.validPrefixSym s.explode = true then some () else none) =
        some () := by simpa using hP
    obtain ⟨s, hs⟩ := destSymbolT_bind_some hh _ hP'
    exact ⟨(hh, ll), i2, hi0, Or.inr ⟨s, hs⟩⟩

private theorem pegUQConstructorName_fail_of_nVHead (tk : Token × Locs)
    (i i' : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (hhead : (∃ s, tk.1 = .alphaT s ∧ isUpperChar (strsub s 0) = false) ∨
      ∃ s, tk.1 = .symbolT s) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nUQConstructorName) id) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  rw [cmlPEG_rules_nUQConstructorName] at hlook
  obtain rfl := Option.some.inj hlook
  rw [resultmap_id] at hr
  subst hr
  rw [pegUQConstructorName, peg_eval_tok_SOME] at hpe
  obtain ⟨hh, ll, hP, hi0, -, -⟩ := hpe
  have htk : tk = (hh, ll) := (List.cons.injEq _ _ _ _).mp hi0 |>.1
  have ht1 : tk.1 = hh := congrArg Prod.fst htk
  have hP' : (destAlphaT hh).bind (fun s =>
      if s ≠ ofString "" ∧ isUpperChar (strsub s 0) then some () else none) =
      some () := by simpa using hP
  rcases hhead with ⟨s, hs, hlow⟩ | ⟨s, hs⟩
  · have hhs : hh = .alphaT s := by rw [← ht1, hs]
    rw [hhs] at hP'
    simp [destAlphaT] at hP'
    have hup : isUpperChar (strsub s 0) = true := by tauto
    rw [hlow] at hup
    simp at hup
  · have hhs : hh = .symbolT s := by rw [← ht1, hs]
    rw [hhs] at hP'
    simp [destAlphaT] at hP'

private theorem nConstructorName_fail_of_nVHead (tk : Token × Locs)
    (i i' : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (hhead : (∃ s, tk.1 = .alphaT s ∧ isUpperChar (strsub s 0) = false) ∨
      ∃ s, tk.1 = .symbolT s) :
    ¬ PegEval cmlPEG (tk :: i, .nt (mkNT .nConstructorName) id) (.success i' r eo) := by
  intro hE
  rw [peg_eval_NT] at hE
  obtain ⟨r0, hr, rule, hlook, hpe⟩ := hE
  simp only [cmlPEG, HolFiniteMapExact.lookup_updateListEq, HolFiniteMapExact.empty] at hlook
  simp [FUPDATE_LIST_HOL_cons, FUPDATE_HOL] at hlook
  subst hlook
  rw [resultmap_id] at hr
  subst hr
  obtain ⟨a, ha, i1, r1, eo1, hb⟩ := pegEval_choicelCml_success cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · obtain ⟨i2, r2, eo2, h2'⟩ := pegEval_pegfCml_head cmlPEG _ _ _ _ _ _ hb
    rw [pnt] at h2'
    exact pegUQConstructorName_fail_of_nVHead tk i i2 r2 eo2 hhead h2'
  · have hP := pegEval_tok_head cmlPEG _ _ tk i i1 r1 eo1 hb
    have hP' : (destLongidT tk.1).bind (fun p =>
        if p.2 ≠ ofString "" ∧ isAlphaChar (strsub p.2 0) ∧
          isUpperChar (strsub p.2 0) then some () else none) = some () := by
      simpa using hP
    obtain ⟨s1, s2, hs⟩ := destLongidT_bind_some tk.1 _ hP'
    rcases hhead with ⟨s, hα, -⟩ | ⟨s, hσ⟩
    · rw [hα] at hs
      simp at hs
    · rw [hσ] at hs
      simp at hs

private theorem pegEval_seqlCml_nil {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i : List (α × Locs)) (f : List δ → List δ) :
    PegEval G (i, seqlCml ([] : List (PegSym α β (List δ) ε)) f)
      (.success i (f []) none) := by
  rw [seqlCml_eq_rawSeql]
  simp only [rawSeql, List.foldr_nil]
  rw [pegEval_pegfCml_cases]
  refine ⟨.success i [] none, PegEval.empty i [], Or.inr ⟨i, [], none, rfl, ?_⟩⟩
  simp

private theorem pegEval_nPbase_of_nV
    (i j : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (h_v : PegEval cmlPEG (i, .nt (mkNT .nV) id) (.success j r eo)) :
    ∃ r1 eo1, PegEval cmlPEG (i, .nt (mkNT .nPbase) id) (.success j r1 eo1) := by
  refine ⟨bindNT .nPbase r, none, ?_⟩
  rw [peg_eval_NT]
  refine ⟨.success j (bindNT .nPbase r) none, rfl, nPbaseRule,
    cmlPEG_rules_nPbase, ?_⟩
  rw [nPbaseRule, pegEval_pegfCml_cases]
  refine ⟨.success j r eo, ?_, Or.inr ⟨j, r, eo, rfl, rfl⟩⟩
  exact (pegEval_choicelCml_cons cmlPEG i (pnt .nV) _ _).mpr
    ⟨.success j r eo, by simpa [pnt] using h_v,
      Or.inl ⟨j, r, eo, rfl, rfl⟩⟩

private theorem nPapp_first_alt_fail (tk : Token × Locs)
    (rest i1 : List (Token × Locs)) (r1 : List PT) (eo1 : Option (Locs × List HolChar))
    (hhead : (∃ s, tk.1 = .alphaT s ∧ isUpperChar (strsub s 0) = false) ∨
      ∃ s, tk.1 = .symbolT s) :
    ¬ PegEval cmlPEG (tk :: rest, nPappFirstAlt) (.success i1 r1 eo1) := by
  intro h
  obtain ⟨i2, r2, eo2, h2⟩ := pegEval_seqlCml_head cmlPEG _ _ _ _ _ _ _ h
  rw [pnt] at h2
  exact nConstructorName_fail_of_nVHead tk rest i2 r2 eo2 hhead h2

private theorem pegEval_nPapp_of_nV
    (i j : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (h_v : PegEval cmlPEG (i, .nt (mkNT .nV) id) (.success j r eo)) :
    ∃ r1 eo1, PegEval cmlPEG (i, .nt (mkNT .nPapp) id) (.success j r1 eo1) := by
  obtain ⟨tk, rest, hi, hhead⟩ := nV_head_token i j r eo h_v
  subst hi
  obtain ⟨rp, eop, h_pbase⟩ := pegEval_nPbase_of_nV (tk :: rest) j r eo h_v
  have hmem : (.nt (mkNT .nConstructorName) id) ∈ Gexprs cmlPEG := by ntsMem
  obtain ⟨r0, h0⟩ := cmlPEG_total (tk :: rest) (.nt (mkNT .nConstructorName) id) hmem
  obtain ⟨fl, fe, hfail⟩ : ∃ fl fe, PegEval cmlPEG
      (tk :: rest, .nt (mkNT .nConstructorName) id) (.failure fl fe) := by
    cases r0 with
    | success i' r' eo' =>
      exact absurd h0 (nConstructorName_fail_of_nVHead tk rest i' r' eo' hhead)
    | failure fl fe => exact ⟨fl, fe, h0⟩
  have hfirst : PegEval cmlPEG (tk :: rest, nPappFirstAlt) (.failure fl fe) := by
    rw [nPappFirstAlt]
    exact (pegEval_seqlCml_cons _ cmlPEG (tk :: rest) _ _ _).mpr
      (Or.inl ⟨fl, fe, by simpa [pnt] using hfail, rfl⟩)
  have hsecond : PegEval cmlPEG (tk :: rest,
      pegfCml (pnt .nPbase) (bindNT .nPapp)) (.success j (bindNT .nPapp rp) none) := by
    rw [pegEval_pegfCml_cases]
    refine ⟨.success j rp eop, ?_, Or.inr ⟨j, rp, eop, rfl, rfl⟩⟩
    simpa [pnt] using h_pbase
  have hsecondChoice : PegEval cmlPEG (tk :: rest,
      choicelCml [pegfCml (pnt .nPbase) (bindNT .nPapp)])
      (.success j (bindNT .nPapp rp) none) :=
    (pegEval_choicelCml_cons cmlPEG (tk :: rest) (pegfCml (pnt .nPbase) (bindNT .nPapp))
      [] _).mpr
      ⟨.success j (bindNT .nPapp rp) none, hsecond,
        Or.inl ⟨j, bindNT .nPapp rp, none, rfl, rfl⟩⟩
  let eo1 := optmax maxErr (some (fl, fe)) (none : Option (Locs × List HolChar))
  refine ⟨bindNT .nPapp rp, eo1, ?_⟩
  rw [peg_eval_NT]
  refine ⟨.success j (bindNT .nPapp rp) eo1, rfl, nPappRule,
    cmlPEG_rules_nPapp, ?_⟩
  rw [nPappRule]
  exact (pegEval_choicelCml_cons cmlPEG (tk :: rest) nPappFirstAlt
      [pegfCml (pnt .nPbase) (bindNT .nPapp)] _).mpr
    ⟨.failure fl fe, hfirst,
      Or.inr ⟨.success j (bindNT .nPapp rp) none, fl, fe, j,
        bindNT .nPapp rp, none, eof, cmlPEG.tokEof, rfl, hsecondChoice,
        Or.inl ⟨rfl, rfl⟩⟩⟩

private theorem pegEval_nPcons_of_nV_and_stop
    (i j : List (Token × Locs)) (r : List PT) (eo : Option (Locs × List HolChar))
    (h_v : PegEval cmlPEG (i, .nt (mkNT .nV) id) (.success j r eo))
    (hstop : j ≠ [] → (holHd j).1 ∈ stoppers .nPcons) :
    ∃ r1 eo1, PegEval cmlPEG (i, .nt (mkNT .nPcons) id) (.success j r1 eo1) := by
  obtain ⟨rp, eop, h_papp⟩ := pegEval_nPapp_of_nV i j r eo h_v
  have h_inner_fail : ∃ fl fe, PegEval cmlPEG (j,
      seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id) (.failure fl fe) := by
    cases j with
    | nil =>
      refine ⟨eof, cmlPEG.tokEof, ?_⟩
      rw [pegEval_seqlCml_cons]
      refine Or.inl ⟨eof, cmlPEG.tokEof, ?_, rfl⟩
      rw [tokeq]
      exact (peg_eval_tok_NIL cmlPEG _ _ _).mpr rfl
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hmem := hstop (by simp)
      have hneq : tk ≠ .symbolT (ofString "::") := by
        intro heq
        rw [heq] at hmem
        simp [holHd, stoppers] at hmem
      have htokFail : PegEval cmlPEG ((tk, l) :: tl,
          tokeq (.symbolT (ofString "::"))) (.failure l cmlPEG.tokFalse) := by
        rw [tokeq, peg_eval_tok_CONS_NONE]
        refine ⟨tk, l, rfl, rfl, rfl, ?_⟩
        simp [hneq]
      refine ⟨l, cmlPEG.tokFalse, ?_⟩
      rw [pegEval_seqlCml_cons]
      exact Or.inl ⟨l, cmlPEG.tokFalse, htokFail, rfl⟩
  obtain ⟨fl, fe, h_inner⟩ := h_inner_fail
  have h_try : PegEval cmlPEG (j,
      tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id))
      (.success j [] (optmax maxErr (some (fl, fe)) none)) := by
    rw [pegEval_try]
    exact Or.inl ⟨fl, fe, h_inner, rfl⟩
  have h_tail : PegEval cmlPEG (j,
      seqlCml [tryCml (seqlCml [tokeq (.symbolT (ofString "::")), pnt .nPcons] id)] id)
      (.success j [] none) := by
    rw [pegEval_seqlCml_cons]
    refine Or.inr (Or.inr ⟨[], j, j, [],
      optmax maxErr (some (fl, fe)) none, none, h_try, ?_, ?_⟩)
    · exact pegEval_seqlCml_nil cmlPEG j id
    · simp
  refine ⟨bindNT .nPcons rp, none, ?_⟩
  rw [peg_eval_NT]
  refine ⟨.success j (bindNT .nPcons rp) none, rfl, nPconsRule,
    cmlPEG_rules_nPcons, ?_⟩
  rw [nPconsRule]
  exact (pegEval_seqlCml_cons_some cmlPEG i (pnt .nPapp) _ (bindNT .nPcons) j
      (bindNT .nPcons rp) none).mpr
    ⟨j, rp, [], eop, by simpa [pnt] using h_papp, h_tail, by simp⟩

/-- Original `Pattern_nV_nCons` (`pegCompleteScript.sml:1315`, source-local):
    a successful `nV` parse ending at a tail whose first token is a
    `nPcons` stop token yields a successful `nPcons` parse with the same tail.

    Length note: HOL's proof is 47 lines; the Lean port of the rule walk and
    token-discrimination helpers is about 220 lines because the rule-table
    lookups and token cases that HOL discharges with `simp`/`gvs` are spelled
    out. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "Pattern_nV_nCons"]
theorem pattern_nV_nCons
    (i j : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i, .nt (mkNT .nV) id) (.success j r eo) ∧
      (j ≠ [] → (holHd j).1 ∈ stoppers .nPcons)) :
    ∃ r1 eo1, PegEval cmlPEG (i, .nt (mkNT .nPcons) id) (.success j r1 eo1) := by
  obtain ⟨h_v, hstop⟩ := h
  exact pegEval_nPcons_of_nV_and_stop i j r eo h_v hstop

end Flapjack.CakeParser
