module

public import Flapjack.CakeParser.PegComplete.TypeMonoCore

@[expose] public section

/-! Counterpart of `Type_input_monotone`
(`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`): the `nTbase`
ordered-choice case and the assembling theorem. The shared rule-shape lemmas
and macro live in `PegComplete.TypeMonoCore`. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private noncomputable def nTbA1 : CmlRule :=
  seqlCml [tokeq .lparT, pnt .nType, tokeq .rparT] (bindNT .nTbase)

private noncomputable def nTbA2 : CmlRule :=
  seqlCml [tokeq .lparT, pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
    (bindNT .nTbase)

private noncomputable def nTbA3 : CmlRule :=
  .tok isTyvarT (fun t => bindNT .nTbase (mktokLf t))

private noncomputable def nTbA4 : CmlRule :=
  pegfCml (pnt .nTyOp) (bindNT .nTbase)

private theorem nTbaseRule_eq :
    nTbaseRule = choicelCml [nTbA1, nTbA2, nTbA3, nTbA4] := rfl

private theorem nTbA1_fail_of_nType
    (l0 : Locs) {i1 : List (Token × Locs)} {cl : Locs}
    {iComma : List (Token × Locs)} {rhT : List CmlPT}
    {eoT : Option (Locs × List HolChar)}
    (hType : PegEval cmlPEG (i1, .nt (mkNT .nType) id)
      (.success ((.commaT, cl) :: iComma) rhT eoT)) :
    PegEval cmlPEG ((.lparT, l0) :: i1, nTbA1)
      (.failure cl cmlPEG.tokFalse) := by
  have hTypePnt : PegEval cmlPEG (i1, pnt .nType)
      (.success ((.commaT, cl) :: iComma) rhT eoT) := by
    simpa [pnt] using hType
  have hrparFail : PegEval cmlPEG ((.commaT, cl) :: iComma, tokeq .rparT)
      (.failure cl cmlPEG.tokFalse) :=
    pegEval_tokeq_failure_ne (G := cmlPEG) .rparT (tk := .commaT)
      (l := cl) (rest := iComma) (by simp)
  have htailFail := peg_seql_cons_failure_of_tail (G := cmlPEG)
    (pnt .nType) [tokeq .rparT] id hTypePnt
    (peg_seql_single_failure (G := cmlPEG) (tokeq .rparT) id hrparFail)
  have hlp : PegEval cmlPEG ((.lparT, l0) :: i1, tokeq .lparT)
      (.success i1 (mktokLf (.lparT, l0)) none) :=
    pegEval_tokeq_self (G := cmlPEG) (.lparT) l0 i1
  simpa [nTbA1] using
    (peg_seql_cons_failure_of_tail (G := cmlPEG) (tokeq .lparT)
      [pnt .nType, tokeq .rparT] (bindNT .nTbase) hlp htailFail)

private theorem typeMono_nTbase (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTbase i0) : TypeMonoAt .nTbase i0 := by
  intro _hmem i r sfx eo _hst _hstx h
  have hrule := peg_nt_rule_eval cmlPEG_rules_nTbase h
  rw [nTbaseRule_eq] at hrule
  rw [peg_choicel_cons_success_iff] at hrule
  rcases hrule with hA | ⟨eo2, fl1, fe1, hAfail, htailBCD, heo_eq⟩
  · simp [nTbA1, peg_step] at hA
    obtain ⟨i1, l0, hi0, rh, l1, ⟨eo1, h1⟩, heo, hr⟩ := hA
    have hi1_lt : i1.length < i0.length := by
      rw [hi0]
      simp
    have h1ext := ih .nType i1 (typeMeasure_lt_of_lt hi1_lt)
      (by mono_side) ((.rparT, l1) :: i) rh sfx eo1
      (fun _ => by simp [holHd, stoppers, firstSet_nTyOp]) (fun hh => by cases hh.1)
      h1
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTbase) id)
        (.success (i ++ sfx) r eo) := by
      apply peg_nt_of_rule cmlPEG_rules_nTbase
      rw [nTbaseRule_eq, peg_choicel_cons_success_iff]
      refine Or.inl ?_
      rw [nTbA1]
      peg_unfold
      refine ⟨i1 ++ sfx, l0, ?_, rh, l1, ⟨eo1, ?_⟩, heo, hr⟩
      · rw [hi0, List.cons_append]
      · simpa [List.cons_append] using h1ext
    exact hgoal
  · rw [peg_choicel_cons_success_iff] at htailBCD
    rcases htailBCD with hB | ⟨eo3, flB, feB, hBfail, hCD, heo2_eq⟩
    · simp [nTbA2, peg_step] at hB
      obtain ⟨i1, l0, hi0, rh, i2, l1, ⟨eo1, h1⟩, rty, ⟨eo2', h2⟩, heo2,
        hr⟩ := hB
      have heo2' : eo2 = none := by rw [heo2]
      have hi1_lt : i1.length < i0.length := by
        rw [hi0]
        simp
      have h1ext := ih .nTypeList2 i1 (typeMeasure_lt_of_lt hi1_lt)
        (by mono_side) ((.rparT, l1) :: i2) rh sfx eo1
        (fun _ => by simp [holHd, stoppers, firstSet_nTyOp]) (fun hh => by cases hh.1)
        h1
      have h2ext : PegEval cmlPEG (i2 ++ sfx,
          .nt (mkNT .nTyOp) id) (.success (i ++ sfx) rty eo2') :=
        ((nTyOp_input_monotone' i2 i rty eo2' sfx h2) _).mpr rfl
      have h1r := peg_nt_rule_eval cmlPEG_rules_nTypeList2 h1
      rw [nTypeList2Rule_unfold] at h1r
      rw [pegEval_seqlCml_cons_some] at h1r
      obtain ⟨j1, rhT, rtT, eoT, hTypeRaw, hcommaTail, -⟩ := h1r
      rw [pegEval_seqlCml_cons_some] at hcommaTail
      obtain ⟨j2, rComma, rtTail, eoComma, hComma, -, -⟩ := hcommaTail
      rw [pegEval_tokeq_success] at hComma
      obtain ⟨cl, iComma, hj1, -, -, -⟩ := hComma
      have hType : PegEval cmlPEG (i1, .nt (mkNT .nType) id)
          (.success ((.commaT, cl) :: iComma) rhT eoT) := by
        simpa [pnt, hj1] using hTypeRaw
      have hAorigFail := nTbA1_fail_of_nType l0 hType
      have hAorigFail' : PegEval cmlPEG (i0, nTbA1)
          (.failure cl cmlPEG.tokFalse) := by
        simpa [hi0] using hAorigFail
      obtain ⟨hfl, hfe⟩ := peg_failure_fields_eq cmlPEG hAfail hAorigFail'
      have hTypeExt := ih .nType i1 (typeMeasure_lt_of_lt hi1_lt)
        (by mono_side) ((.commaT, cl) :: iComma) rhT sfx eoT
        (fun _ => by simp [holHd, stoppers, firstSet_nTyOp]) (fun hh => by cases hh.1)
        hType
      have hTypeExt' : PegEval cmlPEG (i1 ++ sfx, .nt (mkNT .nType) id)
          (.success ((.commaT, cl) :: (iComma ++ sfx)) rhT eoT) := by
        simpa [List.cons_append] using hTypeExt
      have hAextFail := nTbA1_fail_of_nType l0 hTypeExt'
      have hAfailExt : PegEval cmlPEG (i0 ++ sfx, nTbA1)
          (.failure fl1 fe1) := by
        simpa [hi0, List.cons_append, hfl, hfe] using hAextFail
      have hBext : PegEval cmlPEG (i0 ++ sfx, nTbA2)
          (.success (i ++ sfx) r eo2) := by
        rw [nTbA2]
        peg_unfold
        refine ⟨i1 ++ sfx, l0, ?_, rh, i2 ++ sfx, l1, ⟨eo1, ?_⟩,
          rty, ⟨eo2', ?_⟩, heo2', hr⟩
        · rw [hi0, List.cons_append]
        · simpa [List.cons_append] using h1ext
        · simpa using h2ext
      have htailB : PegEval cmlPEG (i0 ++ sfx, choicelCml [nTbA2, nTbA3, nTbA4])
          (.success (i ++ sfx) r eo2) := by
        rw [peg_choicel_cons_success_iff]
        exact Or.inl hBext
      have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTbase) id)
          (.success (i ++ sfx) r eo) := by
        apply peg_nt_of_rule cmlPEG_rules_nTbase
        rw [nTbaseRule_eq, peg_choicel_cons_success_iff]
        exact Or.inr ⟨eo2, fl1, fe1, hAfailExt, htailB, heo_eq⟩
      exact hgoal
    · rw [peg_choicel_cons_success_iff] at hCD
      rcases hCD with hC | ⟨eo4, flC, feC, hCfail, hD, heo3_eq⟩
      · simp only [nTbA3, peg_eval_tok_SOME] at hC
        obtain ⟨tk, l, hP, hi0, hrC, heo3⟩ := hC
        have heo3' : eo3 = none := by rw [heo3]
        have hne_lpar : tk ≠ .lparT := by
          intro heq
          rw [heq] at hP
          simp [isTyvarT] at hP
        have hfAorig : PegEval cmlPEG (i0, nTbA1)
            (.failure l cmlPEG.tokFalse) := by
          rw [hi0, nTbA1]
          exact peg_seql_tok_fail_of_ne .lparT [pnt .nType, tokeq .rparT]
            (bindNT .nTbase) (tk := tk) (l := l) (i := i) hne_lpar
        obtain ⟨hfl1, hfe1⟩ := peg_failure_fields_eq cmlPEG hAfail hfAorig
        have hfBorig : PegEval cmlPEG (i0, nTbA2)
            (.failure l cmlPEG.tokFalse) := by
          rw [hi0, nTbA2]
          exact peg_seql_tok_fail_of_ne .lparT
            [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
            (bindNT .nTbase) (tk := tk) (l := l) (i := i) hne_lpar
        obtain ⟨hflB, hfeB⟩ := peg_failure_fields_eq cmlPEG hBfail hfBorig
        have hfAext : PegEval cmlPEG (i0 ++ sfx, nTbA1)
            (.failure fl1 fe1) := by
          have h : PegEval cmlPEG (i0 ++ sfx, nTbA1)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA1]
            simpa [List.cons_append] using
              peg_seql_tok_fail_of_ne .lparT [pnt .nType, tokeq .rparT]
                (bindNT .nTbase) (tk := tk) (l := l) (i := i ++ sfx) hne_lpar
          simpa [hfl1, hfe1] using h
        have hfBext : PegEval cmlPEG (i0 ++ sfx, nTbA2)
            (.failure flB feB) := by
          have h : PegEval cmlPEG (i0 ++ sfx, nTbA2)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA2]
            simpa [List.cons_append] using
              peg_seql_tok_fail_of_ne .lparT
                [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
                (bindNT .nTbase) (tk := tk) (l := l) (i := i ++ sfx) hne_lpar
          simpa [hflB, hfeB] using h
        have hCext : PegEval cmlPEG (i0 ++ sfx, nTbA3)
            (.success (i ++ sfx) (bindNT .nTbase (mktokLf (tk, l))) none) := by
          rw [nTbA3, peg_eval_tok_SOME]
          refine ⟨tk, l, hP, ?_, rfl, rfl⟩
          rw [hi0]
          simp
        have hCDext : PegEval cmlPEG (i0 ++ sfx, choicelCml [nTbA3, nTbA4])
            (.success (i ++ sfx) r eo3) := by
          rw [peg_choicel_cons_success_iff]
          refine Or.inl ?_
          simpa [hrC, heo3'] using hCext
        have htailBCDe : PegEval cmlPEG (i0 ++ sfx,
            choicelCml [nTbA2, nTbA3, nTbA4]) (.success (i ++ sfx) r eo2) := by
          rw [peg_choicel_cons_success_iff]
          exact Or.inr ⟨eo3, flB, feB, hfBext, hCDext, heo2_eq⟩
        have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTbase) id)
            (.success (i ++ sfx) r eo) := by
          apply peg_nt_of_rule cmlPEG_rules_nTbase
          rw [nTbaseRule_eq, peg_choicel_cons_success_iff]
          exact Or.inr ⟨eo2, fl1, fe1, hfAext, htailBCDe, heo_eq⟩
        exact hgoal
      · rw [peg_choicel_cons_success_iff] at hD
        rcases hD with hD | ⟨eo5, flD, feD, hDfail, hnil, -⟩
        · simp [nTbA4, peg_step] at hD
          obtain ⟨rty, ⟨eo0, h0⟩, hr4, heo4⟩ := hD
          obtain ⟨tk, l, rest, hi0, hne_lpar, hty_false⟩ :=
            ntTyOp_head_facts i0 i rty eo0 h0
          have h0ext : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id)
              (.success (i ++ sfx) rty eo0) :=
            ((nTyOp_input_monotone' i0 i rty eo0 sfx h0) _).mpr rfl
          have hfAorig : PegEval cmlPEG (i0, nTbA1)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA1]
            exact peg_seql_tok_fail_of_ne .lparT [pnt .nType, tokeq .rparT]
              (bindNT .nTbase) (tk := tk) (l := l) (i := rest) hne_lpar
          obtain ⟨hfl1, hfe1⟩ := peg_failure_fields_eq cmlPEG hAfail hfAorig
          have hfBorig : PegEval cmlPEG (i0, nTbA2)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA2]
            exact peg_seql_tok_fail_of_ne .lparT
              [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
              (bindNT .nTbase) (tk := tk) (l := l) (i := rest) hne_lpar
          obtain ⟨hflB, hfeB⟩ := peg_failure_fields_eq cmlPEG hBfail hfBorig
          have hCfailOrig : PegEval cmlPEG (i0, nTbA3)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA3]
            exact peg_tok_failure_of_false cmlPEG (f := fun t =>
              bindNT .nTbase (mktokLf t)) hty_false
          obtain ⟨hflC, hfeC⟩ := peg_failure_fields_eq cmlPEG hCfail hCfailOrig
          have hfAext : PegEval cmlPEG (i0 ++ sfx, nTbA1)
              (.failure fl1 fe1) := by
            have h : PegEval cmlPEG (i0 ++ sfx, nTbA1)
                (.failure l cmlPEG.tokFalse) := by
              rw [hi0, nTbA1]
              simpa [List.cons_append] using
                peg_seql_tok_fail_of_ne .lparT [pnt .nType, tokeq .rparT]
                  (bindNT .nTbase) (tk := tk) (l := l) (i := rest ++ sfx) hne_lpar
            simpa [hfl1, hfe1] using h
          have hfBext : PegEval cmlPEG (i0 ++ sfx, nTbA2)
              (.failure flB feB) := by
            have h : PegEval cmlPEG (i0 ++ sfx, nTbA2)
                (.failure l cmlPEG.tokFalse) := by
              rw [hi0, nTbA2]
              simpa [List.cons_append] using
                peg_seql_tok_fail_of_ne .lparT
                  [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
                  (bindNT .nTbase) (tk := tk) (l := l) (i := rest ++ sfx) hne_lpar
            simpa [hflB, hfeB] using h
          have hCfailExt : PegEval cmlPEG (i0 ++ sfx, nTbA3)
              (.failure flC feC) := by
            have h : PegEval cmlPEG (i0 ++ sfx, nTbA3)
                (.failure l cmlPEG.tokFalse) := by
              rw [hi0, nTbA3]
              simpa [List.cons_append] using
                peg_tok_failure_of_false cmlPEG (f := fun t =>
                  bindNT .nTbase (mktokLf t)) (rest := rest ++ sfx) hty_false
            simpa [hflC, hfeC] using h
          have hDext : PegEval cmlPEG (i0 ++ sfx, nTbA4)
              (.success (i ++ sfx) (bindNT .nTbase rty) none) := by
            rw [nTbA4, peg_pegf_success_iff]
            refine ⟨rty, eo0, ?_, rfl, rfl⟩
            simpa [pnt] using h0ext
          have hDchoice : PegEval cmlPEG (i0 ++ sfx, choicelCml [nTbA4])
              (.success (i ++ sfx) r eo4) := by
            rw [peg_choicel_cons_success_iff]
            refine Or.inl ?_
            simpa [hr4, heo4] using hDext
          have hCDext : PegEval cmlPEG (i0 ++ sfx, choicelCml [nTbA3, nTbA4])
              (.success (i ++ sfx) r eo3) := by
            rw [peg_choicel_cons_success_iff]
            exact Or.inr ⟨eo4, flC, feC, hCfailExt, hDchoice, heo3_eq⟩
          have htailBCDe : PegEval cmlPEG (i0 ++ sfx,
              choicelCml [nTbA2, nTbA3, nTbA4]) (.success (i ++ sfx) r eo2) := by
            rw [peg_choicel_cons_success_iff]
            exact Or.inr ⟨eo3, flB, feB, hfBext, hCDext, heo2_eq⟩
          have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTbase) id)
              (.success (i ++ sfx) r eo) := by
            apply peg_nt_of_rule cmlPEG_rules_nTbase
            rw [nTbaseRule_eq, peg_choicel_cons_success_iff]
            exact Or.inr ⟨eo2, fl1, fe1, hfAext, htailBCDe, heo_eq⟩
          exact hgoal
        · rw [peg_choicel_nil_success_iff] at hnil
          exact False.elim hnil

/-- Original `Type_input_monotone` (`pegCompleteScript.sml:1139`): a
    successful parse of a type nonterminal survives appending to the rest of
    the input when the parse's tail starts with a stop token.

    Length note: HOL proves this in 175 lines. This file is 332 lines plus the
    shared rule-shape core (274 lines), 606 lines total (about 3.5x); the
    `nTbase` ordered-choice error bookkeeping remains the largest case. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "Type_input_monotone"]
theorem type_input_monotone
    (N : Nonterminal) (i0 i : List (Token × Locs)) (r : List CmlPT)
    (sfx : List (Token × Locs)) (eo : Option (Locs × List HolChar))
    (h : N ∈ ({.nTypeList2, .nTypeList1, .nType, .nPType, .nDType, .nTbase} :
        Set Nonterminal) ∧
      (i ≠ [] → (holHd i).1 ∈ stoppers N) ∧
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) ∧
      PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id) (.success (i ++ sfx) r eo) := by
  obtain ⟨hmem, hst, hstx, hpe⟩ := h
  have hmem' : N ∈ TypeMonoSet := by simpa [TypeMonoSet] using hmem
  have key : ∀ (m : Nat) (i0 : List (Token × Locs)) (N : Nonterminal),
      i0.length * 100 + ntRank (mkNT N) ≤ m → TypeMonoAt N i0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i0 N hle
      have hbelow : TypeMonoBelow N i0 := by
        intro N' i0' hlt
        exact ih (i0'.length * 100 + ntRank (mkNT N'))
          (Nat.lt_of_lt_of_le hlt hle) i0' N' le_rfl
      intro hN
      simp only [TypeMonoSet, Set.mem_insert_iff, Set.mem_singleton_iff] at hN
      rcases hN with rfl | rfl | rfl | rfl | rfl | rfl
      · exact typeMono_nTypeList2 i0 hbelow (by mono_side)
      · exact typeMono_nTypeList1 i0 hbelow (by mono_side)
      · exact typeMono_nType i0 hbelow (by mono_side)
      · exact typeMono_nPType i0 hbelow (by mono_side)
      · exact typeMono_nDType i0 hbelow (by mono_side)
      · exact typeMono_nTbase i0 hbelow (by mono_side)
  exact key (i0.length * 100 + ntRank (mkNT N)) i0 N le_rfl hmem' i r sfx eo
    hst hstx hpe

end Flapjack.CakeParser
