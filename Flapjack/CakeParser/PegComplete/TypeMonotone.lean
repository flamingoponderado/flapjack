module

public import Flapjack.CakeParser.PegSimp
public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Counterpart of `Type_input_monotone` and its per-nonterminal cases from
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

The case proofs use the shared `peg_nt`/`peg_step` simp sets from `PegSimp`,
the rule-table lookups of `PegCmlRules`, and the forward constructors there. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private def TypeMonoSet : Set Nonterminal :=
  {.nTypeList2, .nTypeList1, .nType, .nPType, .nDType, .nTbase}

private def TypeMonoAt (N : Nonterminal) (i0 : List (Token × Locs)) : Prop :=
  N ∈ TypeMonoSet →
    ∀ (i : List (Token × Locs)) (r : List CmlPT) (sfx : List (Token × Locs))
      (eo : Option (Locs × List HolChar)),
      (i ≠ [] → (holHd i).1 ∈ stoppers N) →
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) →
      PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo) →
      PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id) (.success (i ++ sfx) r eo)

private def TypeMonoBelow (N : Nonterminal) (i0 : List (Token × Locs)) : Prop :=
  ∀ (N' : Nonterminal) (i0' : List (Token × Locs)),
    i0'.length * 100 + ntRank (mkNT N') < i0.length * 100 + ntRank (mkNT N) →
      TypeMonoAt N' i0'

private theorem ntRank_le_sum (N : Sum Nonterminal Nat) : ntRank N ≤ 16 := by
  cases N with
  | inr _ => simp [ntRank]
  | inl n =>
    cases n
    all_goals simp [ntRank]

private theorem typeMeasure_lt_of_lt {N N' : Nonterminal}
    {i0 i1 : List (Token × Locs)} (hlt : i1.length < i0.length) :
    i1.length * 100 + ntRank (mkNT N') < i0.length * 100 + ntRank (mkNT N) := by
  have hN' := ntRank_le_sum (mkNT N')
  have h : i1.length * 100 < i0.length * 100 :=
    Nat.mul_lt_mul_of_pos_right hlt (by decide)
  omega

private theorem typeMeasure_lt_of_le {N N' : Nonterminal}
    {i0 i1 : List (Token × Locs)} (hN : ntRank (mkNT N') < ntRank (mkNT N))
    (hle : i1.length ≤ i0.length) :
    i1.length * 100 + ntRank (mkNT N') < i0.length * 100 + ntRank (mkNT N) := by
  have h : i1.length * 100 ≤ i0.length * 100 := Nat.mul_le_mul_right 100 hle
  omega

private theorem tokeq_fail_of_stopper {N : Nonterminal} {t : Token}
    (i sfx : List (Token × Locs))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers N)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (ht : t ∉ stoppers N) :
    ∃ fl fe, PegEval cmlPEG (i ++ sfx, tokeq t) (.failure fl fe) := by
  cases i with
  | nil =>
    cases sfx with
    | nil =>
      exact ⟨eof, cmlPEG.tokEof, pegEval_tokeq_failure_nil cmlPEG t⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hmem : tk ∈ stoppers N := by
        have := hstx ⟨rfl, by simp⟩
        simpa [holHd] using this
      have hne : tk ≠ t := by
        intro heq
        rw [heq] at hmem
        exact ht hmem
      exact ⟨l, cmlPEG.tokFalse, pegEval_tokeq_failure_ne cmlPEG t hne⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem : tk ∈ stoppers N := by
      have := hst (by simp)
      simpa [holHd] using this
    have hne : tk ≠ t := by
      intro heq
      rw [heq] at hmem
      exact ht hmem
    refine ⟨l, cmlPEG.tokFalse, ?_⟩
    simpa [List.cons_append] using
      pegEval_tokeq_failure_ne (G := cmlPEG) t (tk := tk) (l := l)
        (rest := tl ++ sfx) hne

private theorem seql_tok_fail (t : Token) (rest : List CmlRule)
    (f : List CmlPT → List CmlPT) {i : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar}
    (hf : PegEval cmlPEG (i, tokeq t) (.failure fl fe)) :
    PegEval cmlPEG (i, seqlCml (tokeq t :: rest) f) (.failure fl fe) :=
  peg_seql_cons_failure_of_head cmlPEG (tokeq t) rest f hf

private theorem firstSet_nTyOp_facts {tk : Token}
    (h : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nTyOp)]) :
    tk ≠ .lparT ∧ isTyvarT tk = false := by
  rw [firstSet_nTyOp []] at h
  simp only [Set.mem_union, Set.mem_range] at h
  rcases h with h12 | h3
  · rcases h12 with h1 | h2
    · rcases h1 with ⟨s, hs⟩
      rw [← hs]
      simp [isTyvarT]
    · rcases h2 with ⟨s, hs⟩
      rw [← hs]
      simp [isTyvarT]
  · rcases h3 with ⟨x, hx⟩
    rw [← hx]
    simp [isTyvarT]

private theorem ntTyOp_head_facts (i0 : List (Token × Locs))
    (i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nTyOp) id) (.success i r eo)) :
    ∃ tk l rest, i0 = (tk, l) :: rest ∧ tk ≠ .lparT ∧ isTyvarT tk = false := by
  cases i0 with
  | nil =>
    exfalso
    have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nTyOp) id) [] i r eo
      notPeg0_nTyOp h
    simp at hlt
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem : (.nt (mkNT .nTyOp) id) ∈ Gexprs cmlPEG := by ntsMem
    have hfirst : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nTyOp)] :=
      peg_respects_firstSets' eo r i (Sum.inl .nTyOp) tl l tk
        ⟨h, hmem, notPeg0_nTyOp⟩
    obtain ⟨hne, hty⟩ := firstSet_nTyOp_facts hfirst
    exact ⟨tk, l, tl, rfl, hne, hty⟩

private theorem typeMono_nTypeList2 (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTypeList2 i0) : TypeMonoAt .nTypeList2 i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := h
  peg_unfold at hpe
  obtain ⟨rh, i1, l, ⟨eo1, h1⟩, rt, ⟨eo2, hnt1⟩, heo, hr⟩ := hpe
  have hst_type : ((.commaT, l) :: i1) ≠ [] →
      (holHd ((.commaT, l) :: i1)).1 ∈ stoppers .nType := by
    intro _
    have hmem : (.commaT : Token) ∈ stoppers .nType := by
      simp [stoppers, firstSet_nTyOp]
    simpa [holHd] using hmem
  have hstx_type : ((.commaT, l) :: i1) = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nType := by
    intro hh
    cases hh.1
  have hrank_type : ntRank (mkNT .nType) < ntRank (mkNT .nTypeList2) := by
    simp [ntRank]
  have h1ext := ih .nType i0 (typeMeasure_lt_of_le hrank_type (le_refl _))
    (by simp [TypeMonoSet]) ((.commaT, l) :: i1) rh sfx eo1
    hst_type hstx_type h1
  have hstop_eq : stoppers .nTypeList1 = stoppers .nTypeList2 := by
    simp [stoppers]
  have hst_nt1 : i ≠ [] → (holHd i).1 ∈ stoppers .nTypeList1 := by
    intro hne
    have hmem := hst hne
    simpa [hstop_eq] using hmem
  have hstx_nt1 : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList1 := by
    intro hh
    have hmem := hstx hh
    simpa [hstop_eq] using hmem
  have hlt1 := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nType) id) i0
    ((.commaT, l) :: i1) rh eo1 notPeg0_nType h1
  have hle2 : i1.length ≤ i0.length := by
    simp only [List.length_cons] at hlt1
    omega
  have hrank_nt1 : ntRank (mkNT .nTypeList1) < ntRank (mkNT .nTypeList2) := by
    simp [ntRank]
  have hnt1ext := ih .nTypeList1 i1 (typeMeasure_lt_of_le hrank_nt1 hle2)
    (by simp [TypeMonoSet]) i rt sfx eo2 hst_nt1 hstx_nt1 hnt1
  have h1ext' : PegEval cmlPEG (i0 ++ sfx, pnt .nType)
      (.success (((.commaT, l) :: i1) ++ sfx) rh eo1) := by
    simpa [pnt] using h1ext
  have hcomma_ext : PegEval cmlPEG (((.commaT, l) :: i1) ++ sfx, tokeq .commaT)
      (.success (i1 ++ sfx) (mktokLf (.commaT, l)) none) := by
    simpa [List.cons_append] using
      pegEval_tokeq_self (G := cmlPEG) (.commaT) l (i1 ++ sfx)
  have hnt1' : PegEval cmlPEG (i1 ++ sfx, pnt .nTypeList1)
      (.success (i ++ sfx) rt eo2) := by
    simpa [pnt] using hnt1ext
  have hsingle := peg_seql_single_success (G := cmlPEG) (pnt .nTypeList1) id hnt1'
  have h2_ext : PegEval cmlPEG (((.commaT, l) :: i1) ++ sfx,
      seqlCml [tokeq .commaT, pnt .nTypeList1] id)
      (.success (i ++ sfx) (mktokLf (.commaT, l) ++ rt) none) := by
    simpa using
      (peg_seql_cons_success (G := cmlPEG) (tokeq .commaT) [pnt .nTypeList1] id
        hcomma_ext hsingle)
  have hAext := peg_seql_cons_success (G := cmlPEG) (pnt .nType)
    [tokeq .commaT, pnt .nTypeList1] (bindNT .nTypeList2) h1ext' h2_ext
  have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTypeList2) id)
      (.success (i ++ sfx) (bindNT .nTypeList2 (rh ++ (mktokLf (.commaT, l) ++ rt)))
        none) := by
    apply peg_nt_of_rule cmlPEG_rules_nTypeList2
    rw [nTypeList2Rule_unfold]
    exact hAext
  simpa [hr, heo] using hgoal

private theorem typeMono_nTypeList1 (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTypeList1 i0) : TypeMonoAt .nTypeList1 i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := h
  peg_unfold at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, rt, ⟨eot, htry⟩, heo, hr⟩ := hpe
  have hsub : stoppers .nTypeList1 ⊆ stoppers .nType := by
    intro t ht
    simp [stoppers] at ht ⊢
    tauto
  have hrank_type : ntRank (mkNT .nType) < ntRank (mkNT .nTypeList1) := by
    simp [ntRank]
  rcases htry with ⟨fl, fe, _hin, hi_eq, hrt0, _heot⟩ |
    ⟨i2, l, hi1, rt2, ⟨eo2, hnt1⟩, _heot, hrt_eq⟩
  · have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nTypeList1 := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi_eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi_eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nTypeList1 := by
      intro hh
      exact hstx ⟨by simpa [hi_eq] using hh.1, hh.2⟩
    have h1ext := ih .nType i0 (typeMeasure_lt_of_le hrank_type (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 (fun hne => hsub (hst1 hne))
      (fun hh => hsub (hstx1 hh)) h1
    have ht : (.commaT : Token) ∉ stoppers .nTypeList1 := by
      simp [stoppers, firstSet_nTyOp]
    obtain ⟨fl', fe', htf⟩ := tokeq_fail_of_stopper i sfx hst hstx ht
    have htf1 : PegEval cmlPEG (i1 ++ sfx, tokeq .commaT) (.failure fl' fe') := by
      simpa [hi_eq] using htf
    have hinnerfail := seql_tok_fail .commaT [pnt .nTypeList1] id htf1
    have htry_ext := peg_try_success_of_fail (G := cmlPEG)
      (seqlCml [tokeq .commaT, pnt .nTypeList1] id) hinnerfail
    have htail_ext : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)] id)
        (.success (i1 ++ sfx) rt none) := by
      simpa [hrt0] using
        (peg_seql_single_success (G := cmlPEG)
          (tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)) id htry_ext)
    have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nType)
        (.success (i1 ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nType)
      [tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
      (bindNT .nTypeList1) hhead htail_ext
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTypeList1) id)
        (.success (i1 ++ sfx) (bindNT .nTypeList1 (rh ++ rt)) none) := by
      apply peg_nt_of_rule cmlPEG_rules_nTypeList1
      rw [nTypeList1Rule_unfold]
      exact hseq
    simpa [hi_eq, hr, heo] using hgoal
  · subst i1
    have hst_type : ((.commaT, l) :: i2) ≠ [] →
        (holHd ((.commaT, l) :: i2)).1 ∈ stoppers .nType := by
      intro _
      have hmem : (.commaT : Token) ∈ stoppers .nType := by
        simp [stoppers, firstSet_nTyOp]
      simpa [holHd] using hmem
    have hstx_type : ((.commaT, l) :: i2) = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      cases hh.1
    have h1ext := ih .nType i0 (typeMeasure_lt_of_le hrank_type (le_refl _))
      (by simp [TypeMonoSet]) ((.commaT, l) :: i2) rh sfx eo1
      hst_type hstx_type h1
    have hi2_lt : i2.length < i0.length := by
      have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nType) id) i0
        ((.commaT, l) :: i2) rh eo1 notPeg0_nType h1
      simp only [List.length_cons] at hlt
      omega
    have hnt1ext := ih .nTypeList1 i2 (typeMeasure_lt_of_lt hi2_lt)
      (by simp [TypeMonoSet]) i rt2 sfx eo2 hst hstx hnt1
    have hcomma_ext : PegEval cmlPEG (((.commaT, l) :: i2) ++ sfx,
        tokeq .commaT) (.success (i2 ++ sfx) (mktokLf (.commaT, l)) none) := by
      simpa [List.cons_append] using
        pegEval_tokeq_self (G := cmlPEG) (.commaT) l (i2 ++ sfx)
    have hnt1' : PegEval cmlPEG (i2 ++ sfx, pnt .nTypeList1)
        (.success (i ++ sfx) rt2 eo2) := by
      simpa [pnt] using hnt1ext
    have hsingle := peg_seql_single_success (G := cmlPEG) (pnt .nTypeList1) id hnt1'
    have hinner_ext := peg_seql_cons_success (G := cmlPEG) (tokeq .commaT)
      [pnt .nTypeList1] id hcomma_ext hsingle
    have htry_ext := peg_try_success_of_success (G := cmlPEG) _ hinner_ext
    have htail_ext : PegEval cmlPEG (((.commaT, l) :: i2) ++ sfx,
        seqlCml [tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)] id)
        (.success (i ++ sfx) rt none) := by
      have h := peg_seql_single_success (G := cmlPEG)
        (tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)) id htry_ext
      simpa [hrt_eq] using h
    have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nType)
        (.success (((.commaT, l) :: i2) ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nType)
      [tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id)]
      (bindNT .nTypeList1) hhead htail_ext
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTypeList1) id)
        (.success (i ++ sfx) (bindNT .nTypeList1 (rh ++ rt)) none) := by
      apply peg_nt_of_rule cmlPEG_rules_nTypeList1
      rw [nTypeList1Rule_unfold]
      exact hseq
    simpa [hr, heo] using hgoal

private theorem typeMono_nType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nType i0) : TypeMonoAt .nType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := h
  peg_unfold at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, rt, ⟨eot, htry⟩, heo, hr⟩ := hpe
  have hsub : stoppers .nType ⊆ stoppers .nPType := by
    intro t ht
    simp [stoppers] at ht ⊢
    tauto
  have hrank_pt : ntRank (mkNT .nPType) < ntRank (mkNT .nType) := by
    simp [ntRank]
  rcases htry with ⟨fl, fe, _hin, hi_eq, hrt0, _heot⟩ |
    ⟨i2, l, hi1, rt2, ⟨eo2, hnt1⟩, _heot, hrt_eq⟩
  · have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nType := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi_eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi_eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      exact hstx ⟨by simpa [hi_eq] using hh.1, hh.2⟩
    have h1ext := ih .nPType i0 (typeMeasure_lt_of_le hrank_pt (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 (fun hne => hsub (hst1 hne))
      (fun hh => hsub (hstx1 hh)) h1
    have ht : (.arrowT : Token) ∉ stoppers .nType := by
      simp [stoppers, firstSet_nTyOp]
    obtain ⟨fl', fe', htf⟩ := tokeq_fail_of_stopper i sfx hst hstx ht
    have htf1 : PegEval cmlPEG (i1 ++ sfx, tokeq .arrowT) (.failure fl' fe') := by
      simpa [hi_eq] using htf
    have hinnerfail := seql_tok_fail .arrowT [pnt .nType] id htf1
    have htry_ext := peg_try_success_of_fail (G := cmlPEG)
      (seqlCml [tokeq .arrowT, pnt .nType] id) hinnerfail
    have htail_ext : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)] id)
        (.success (i1 ++ sfx) rt none) := by
      simpa [hrt0] using
        (peg_seql_single_success (G := cmlPEG)
          (tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)) id htry_ext)
    have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nPType)
        (.success (i1 ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nPType)
      [tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
      (bindNT .nType) hhead htail_ext
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nType) id)
        (.success (i1 ++ sfx) (bindNT .nType (rh ++ rt)) none) := by
      apply peg_nt_of_rule cmlPEG_rules_nType
      rw [nTypeRule_unfold]
      exact hseq
    simpa [hi_eq, hr, heo] using hgoal
  · subst i1
    have hst_type : ((.arrowT, l) :: i2) ≠ [] →
        (holHd ((.arrowT, l) :: i2)).1 ∈ stoppers .nPType := by
      intro _
      have hmem : (.arrowT : Token) ∈ stoppers .nPType := by
        simp [stoppers, firstSet_nTyOp]
      simpa [holHd] using hmem
    have hstx_type : ((.arrowT, l) :: i2) = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nPType := by
      intro hh
      cases hh.1
    have h1ext := ih .nPType i0 (typeMeasure_lt_of_le hrank_pt (le_refl _))
      (by simp [TypeMonoSet]) ((.arrowT, l) :: i2) rh sfx eo1
      hst_type hstx_type h1
    have hi2_lt : i2.length < i0.length := by
      have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPType) id) i0
        ((.arrowT, l) :: i2) rh eo1 notPeg0_nPType h1
      simp only [List.length_cons] at hlt
      omega
    have hnt1ext := ih .nType i2 (typeMeasure_lt_of_lt hi2_lt)
      (by simp [TypeMonoSet]) i rt2 sfx eo2 hst hstx hnt1
    have hcomma_ext : PegEval cmlPEG (((.arrowT, l) :: i2) ++ sfx,
        tokeq .arrowT) (.success (i2 ++ sfx) (mktokLf (.arrowT, l)) none) := by
      simpa [List.cons_append] using
        pegEval_tokeq_self (G := cmlPEG) (.arrowT) l (i2 ++ sfx)
    have hnt1' : PegEval cmlPEG (i2 ++ sfx, pnt .nType)
        (.success (i ++ sfx) rt2 eo2) := by
      simpa [pnt] using hnt1ext
    have hsingle := peg_seql_single_success (G := cmlPEG) (pnt .nType) id hnt1'
    have hinner_ext := peg_seql_cons_success (G := cmlPEG) (tokeq .arrowT)
      [pnt .nType] id hcomma_ext hsingle
    have htry_ext := peg_try_success_of_success (G := cmlPEG) _ hinner_ext
    have htail_ext : PegEval cmlPEG (((.arrowT, l) :: i2) ++ sfx,
        seqlCml [tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)] id)
        (.success (i ++ sfx) rt none) := by
      have h := peg_seql_single_success (G := cmlPEG)
        (tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)) id htry_ext
      simpa [hrt_eq] using h
    have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nPType)
        (.success (((.arrowT, l) :: i2) ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nPType)
      [tryCml (seqlCml [tokeq .arrowT, pnt .nType] id)]
      (bindNT .nType) hhead htail_ext
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nType) id)
        (.success (i ++ sfx) (bindNT .nType (rh ++ rt)) none) := by
      apply peg_nt_of_rule cmlPEG_rules_nType
      rw [nTypeRule_unfold]
      exact hseq
    simpa [hr, heo] using hgoal

private theorem typeMono_nPType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nPType i0) : TypeMonoAt .nPType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := h
  peg_unfold at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, rt, ⟨eot, htry⟩, heo, hr⟩ := hpe
  have hsub : stoppers .nPType ⊆ stoppers .nDType := by
    intro t ht
    simp [stoppers] at ht ⊢
    tauto
  have hrank_dt : ntRank (mkNT .nDType) < ntRank (mkNT .nPType) := by
    simp [ntRank]
  rcases htry with ⟨fl, fe, _hin, hi_eq, hrt0, _heot⟩ |
    ⟨i2, l, hi1, rt2, ⟨eo2, hnt1⟩, _heot, hrt_eq⟩
  · have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nPType := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi_eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi_eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType := by
      intro hh
      exact hstx ⟨by simpa [hi_eq] using hh.1, hh.2⟩
    have h1ext := ih .nDType i0 (typeMeasure_lt_of_le hrank_dt (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 (fun hne => hsub (hst1 hne))
      (fun hh => hsub (hstx1 hh)) h1
    have ht : (.starT : Token) ∉ stoppers .nPType := by
      simp [stoppers, firstSet_nTyOp]
    obtain ⟨fl', fe', htf⟩ := tokeq_fail_of_stopper i sfx hst hstx ht
    have htf1 : PegEval cmlPEG (i1 ++ sfx, tokeq .starT) (.failure fl' fe') := by
      simpa [hi_eq] using htf
    have hinnerfail := seql_tok_fail .starT [pnt .nPType] id htf1
    have htry_ext := peg_try_success_of_fail (G := cmlPEG)
      (seqlCml [tokeq .starT, pnt .nPType] id) hinnerfail
    have htail_ext : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tryCml (seqlCml [tokeq .starT, pnt .nPType] id)] id)
        (.success (i1 ++ sfx) rt none) := by
      simpa [hrt0] using
        (peg_seql_single_success (G := cmlPEG)
          (tryCml (seqlCml [tokeq .starT, pnt .nPType] id)) id htry_ext)
    have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nDType)
        (.success (i1 ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nDType)
      [tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
      (bindNT .nPType) hhead htail_ext
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nPType) id)
        (.success (i1 ++ sfx) (bindNT .nPType (rh ++ rt)) none) := by
      apply peg_nt_of_rule cmlPEG_rules_nPType
      rw [nPTypeRule_unfold]
      exact hseq
    simpa [hi_eq, hr, heo] using hgoal
  · subst i1
    have hst_type : ((.starT, l) :: i2) ≠ [] →
        (holHd ((.starT, l) :: i2)).1 ∈ stoppers .nDType := by
      intro _
      have hmem : (.starT : Token) ∈ stoppers .nDType := by
        simp [stoppers, firstSet_nTyOp]
      simpa [holHd] using hmem
    have hstx_type : ((.starT, l) :: i2) = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nDType := by
      intro hh
      cases hh.1
    have h1ext := ih .nDType i0 (typeMeasure_lt_of_le hrank_dt (le_refl _))
      (by simp [TypeMonoSet]) ((.starT, l) :: i2) rh sfx eo1
      hst_type hstx_type h1
    have hi2_lt : i2.length < i0.length := by
      have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nDType) id) i0
        ((.starT, l) :: i2) rh eo1 notPeg0_nDType h1
      simp only [List.length_cons] at hlt
      omega
    have hnt1ext := ih .nPType i2 (typeMeasure_lt_of_lt hi2_lt)
      (by simp [TypeMonoSet]) i rt2 sfx eo2 hst hstx hnt1
    have hcomma_ext : PegEval cmlPEG (((.starT, l) :: i2) ++ sfx,
        tokeq .starT) (.success (i2 ++ sfx) (mktokLf (.starT, l)) none) := by
      simpa [List.cons_append] using
        pegEval_tokeq_self (G := cmlPEG) (.starT) l (i2 ++ sfx)
    have hnt1' : PegEval cmlPEG (i2 ++ sfx, pnt .nPType)
        (.success (i ++ sfx) rt2 eo2) := by
      simpa [pnt] using hnt1ext
    have hsingle := peg_seql_single_success (G := cmlPEG) (pnt .nPType) id hnt1'
    have hinner_ext := peg_seql_cons_success (G := cmlPEG) (tokeq .starT)
      [pnt .nPType] id hcomma_ext hsingle
    have htry_ext := peg_try_success_of_success (G := cmlPEG) _ hinner_ext
    have htail_ext : PegEval cmlPEG (((.starT, l) :: i2) ++ sfx,
        seqlCml [tryCml (seqlCml [tokeq .starT, pnt .nPType] id)] id)
        (.success (i ++ sfx) rt none) := by
      have h := peg_seql_single_success (G := cmlPEG)
        (tryCml (seqlCml [tokeq .starT, pnt .nPType] id)) id htry_ext
      simpa [hrt_eq] using h
    have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nDType)
        (.success (((.starT, l) :: i2) ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nDType)
      [tryCml (seqlCml [tokeq .starT, pnt .nPType] id)]
      (bindNT .nPType) hhead htail_ext
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nPType) id)
        (.success (i ++ sfx) (bindNT .nPType (rh ++ rt)) none) := by
      apply peg_nt_of_rule cmlPEG_rules_nPType
      rw [nPTypeRule_unfold]
      exact hseq
    simpa [hr, heo] using hgoal

private theorem typeMono_nDType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nDType i0) : TypeMonoAt .nDType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := h
  peg_unfold at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, ptsList, ⟨eo2, eo3, hlist⟩, heo, hr⟩ := hpe
  have hlist' : PegEvalList cmlPEG (i1, .nt (mkNT .nTyOp) id)
      (i, ptsList, (eo2, eo3)) := by
    simpa using hlist
  have hst_tbase : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nTbase := by
    intro _
    simp [stoppers]
  have hstx_tbase : i1 = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nTbase := by
    intro _
    simp [stoppers]
  have hrank_tbase : ntRank (mkNT .nTbase) < ntRank (mkNT .nDType) := by
    simp [ntRank]
  have h1ext := ih .nTbase i0 (typeMeasure_lt_of_le hrank_tbase (le_refl _))
    (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_tbase hstx_tbase h1
  obtain ⟨res', hlist_ext⟩ :=
    nTyOplist_input_monotone ptsList (eo2, eo3) i1 i sfx hlist' hstx
  have hrpt_ext : PegEval cmlPEG (i1 ++ sfx,
      .rpt (pnt .nTyOp) List.flatten)
      (.success (i ++ sfx) (List.flatten ptsList) (some res')) :=
    peg_rpt_success_of_list (G := cmlPEG) (pnt .nTyOp) List.flatten hlist_ext
  have htail_ext : PegEval cmlPEG (i1 ++ sfx,
      seqlCml [.rpt (pnt .nTyOp) List.flatten] id)
      (.success (i ++ sfx) (List.flatten ptsList) none) := by
    simpa using
      (peg_seql_single_success (G := cmlPEG) (.rpt (pnt .nTyOp) List.flatten)
        id hrpt_ext)
  have hhead : PegEval cmlPEG (i0 ++ sfx, pnt .nTbase)
      (.success (i1 ++ sfx) rh eo1) := by
    simpa [pnt] using h1ext
  have hseq := peg_seql_cons_success (G := cmlPEG) (pnt .nTbase)
    [.rpt (pnt .nTyOp) List.flatten] (fun subs =>
      match subs with
      | [] => []
      | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
          (mkNd (mkNT .nDType) [h]) t])
    hhead htail_ext
  have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nDType) id)
      (.success (i ++ sfx)
        (match rh ++ List.flatten ptsList with
          | [] => []
          | h :: t => [List.foldl (fun a b => mkNd (mkNT .nDType) [a, b])
              (mkNd (mkNT .nDType) [h]) t]) none) := by
    apply peg_nt_of_rule cmlPEG_rules_nDType
    rw [nDTypeRule_unfold]
    exact hseq
  rw [hr, heo]
  exact hgoal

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

private theorem typeMono_nTbase (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTbase i0) : TypeMonoAt .nTbase i0 := by
  intro _hmem i r sfx eo _hst _hstx h
  have hrule := peg_nt_rule_eval cmlPEG_rules_nTbase h
  rw [nTbaseRule_eq] at hrule
  rw [peg_choicel_cons_success_iff] at hrule
  rcases hrule with hA | ⟨eo2, fl1, fe1, hAfail, htailBCD, heo_eq⟩
  · simp [nTbA1, peg_step] at hA
    obtain ⟨i1, l0, hi0, rh, l1, ⟨eo1, h1⟩, heo, hr⟩ := hA
    have hst_type : ((.rparT, l1) :: i) ≠ [] →
        (holHd ((.rparT, l1) :: i)).1 ∈ stoppers .nType := by
      intro _
      have hmem : (.rparT : Token) ∈ stoppers .nType := by
        simp [stoppers, firstSet_nTyOp]
      simpa [holHd] using hmem
    have hstx_type : ((.rparT, l1) :: i) = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      cases hh.1
    have hi1_lt : i1.length < i0.length := by
      rw [hi0]
      simp
    have h1ext := ih .nType i1 (typeMeasure_lt_of_lt hi1_lt)
      (by simp [TypeMonoSet]) ((.rparT, l1) :: i) rh sfx eo1
      hst_type hstx_type h1
    have hlp : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
        (.success (i1 ++ sfx) (mktokLf (.lparT, l0)) none) := by
      rw [hi0]
      simpa [List.cons_append] using
        pegEval_tokeq_self (G := cmlPEG) (.lparT) l0 (i1 ++ sfx)
    have hty : PegEval cmlPEG (i1 ++ sfx, pnt .nType)
        (.success (((.rparT, l1) :: i) ++ sfx) rh eo1) := by
      simpa [pnt] using h1ext
    have htokR : PegEval cmlPEG (((.rparT, l1) :: i) ++ sfx, tokeq .rparT)
        (.success (i ++ sfx) (mktokLf (.rparT, l1)) none) := by
      simpa [List.cons_append] using
        pegEval_tokeq_self (G := cmlPEG) (.rparT) l1 (i ++ sfx)
    have htail := peg_seql_cons_success (G := cmlPEG) (pnt .nType)
      [tokeq .rparT] id hty
      (peg_seql_single_success (G := cmlPEG) (tokeq .rparT) id htokR)
    have hAext := peg_seql_cons_success (G := cmlPEG) (tokeq .lparT)
      [pnt .nType, tokeq .rparT] (bindNT .nTbase) hlp htail
    have hgoal : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTbase) id)
        (.success (i ++ sfx) r eo) := by
      apply peg_nt_of_rule cmlPEG_rules_nTbase
      rw [nTbaseRule_eq, peg_choicel_cons_success_iff]
      refine Or.inl ?_
      simpa [nTbA1, hr, heo] using hAext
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
      have hst_type : ((.rparT, l1) :: i2) ≠ [] →
          (holHd ((.rparT, l1) :: i2)).1 ∈ stoppers .nTypeList2 := by
        intro _
        have hmem : (.rparT : Token) ∈ stoppers .nTypeList2 := by
          simp [stoppers, firstSet_nTyOp]
        simpa [holHd] using hmem
      have hstx_type : ((.rparT, l1) :: i2) = [] ∧ sfx ≠ [] →
          (holHd sfx).1 ∈ stoppers .nTypeList2 := by
        intro hh
        cases hh.1
      have h1ext := ih .nTypeList2 i1 (typeMeasure_lt_of_lt hi1_lt)
        (by simp [TypeMonoSet]) ((.rparT, l1) :: i2) rh sfx eo1
        hst_type hstx_type h1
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
      have hTypePnt : PegEval cmlPEG (i1, pnt .nType)
          (.success ((.commaT, cl) :: iComma) rhT eoT) := by
        simpa [pnt] using hType
      have hrparFail : PegEval cmlPEG ((.commaT, cl) :: iComma, tokeq .rparT)
          (.failure cl cmlPEG.tokFalse) :=
        pegEval_tokeq_failure_ne (G := cmlPEG) .rparT (tk := .commaT)
          (l := cl) (rest := iComma) (by simp)
      have hlp : PegEval cmlPEG (i0, tokeq .lparT)
          (.success i1 (mktokLf (.lparT, l0)) none) := by
        rw [hi0]
        exact pegEval_tokeq_self (G := cmlPEG) (.lparT) l0 i1
      have htailFail := peg_seql_cons_failure_of_tail (G := cmlPEG)
        (pnt .nType) [tokeq .rparT] id hTypePnt
        (peg_seql_single_failure (G := cmlPEG) (tokeq .rparT) id hrparFail)
      have hAorigFail := peg_seql_cons_failure_of_tail (G := cmlPEG)
        (tokeq .lparT) [pnt .nType, tokeq .rparT] (bindNT .nTbase)
        hlp htailFail
      have hEq := peg_det_failure cmlPEG hAfail hAorigFail
      simp only [PegResult.failure.injEq] at hEq
      obtain ⟨hfl, hfe⟩ := hEq
      have hTypeExt := ih .nType i1 (typeMeasure_lt_of_lt hi1_lt)
        (by simp [TypeMonoSet]) ((.commaT, cl) :: iComma) rhT sfx eoT
        (by
          intro _
          have hmem : (.commaT : Token) ∈ stoppers .nType := by
            simp [stoppers, firstSet_nTyOp]
          simpa [holHd] using hmem)
        (fun hh => by cases hh.1) hType
      have hTypePntExt : PegEval cmlPEG (i1 ++ sfx, pnt .nType)
          (.success ((.commaT, cl) :: (iComma ++ sfx)) rhT eoT) := by
        simpa [pnt, List.cons_append] using hTypeExt
      have hrparFailExt : PegEval cmlPEG
          ((.commaT, cl) :: (iComma ++ sfx), tokeq .rparT)
          (.failure cl cmlPEG.tokFalse) :=
        pegEval_tokeq_failure_ne (G := cmlPEG) .rparT (tk := .commaT)
          (l := cl) (rest := iComma ++ sfx) (by simp)
      have hlpExt : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
          (.success (i1 ++ sfx) (mktokLf (.lparT, l0)) none) := by
        rw [hi0]
        simpa [List.cons_append] using
          pegEval_tokeq_self (G := cmlPEG) (.lparT) l0 (i1 ++ sfx)
      have htailFailExt := peg_seql_cons_failure_of_tail (G := cmlPEG)
        (pnt .nType) [tokeq .rparT] id hTypePntExt
        (peg_seql_single_failure (G := cmlPEG) (tokeq .rparT) id hrparFailExt)
      have hAextFail := peg_seql_cons_failure_of_tail (G := cmlPEG)
        (tokeq .lparT) [pnt .nType, tokeq .rparT] (bindNT .nTbase)
        hlpExt htailFailExt
      have hAfailExt : PegEval cmlPEG (i0 ++ sfx, nTbA1)
          (.failure fl1 fe1) := by
        simpa [nTbA1, hfl, hfe] using hAextFail
      have h1ext' : PegEval cmlPEG (i1 ++ sfx, pnt .nTypeList2)
          (.success (((.rparT, l1) :: i2) ++ sfx) rh eo1) := by
        simpa [pnt] using h1ext
      have h2ext' : PegEval cmlPEG (i2 ++ sfx, pnt .nTyOp)
          (.success (i ++ sfx) rty eo2') := by
        simpa [pnt] using h2ext
      have hlpB : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
          (.success (i1 ++ sfx) (mktokLf (.lparT, l0)) none) := by
        rw [hi0]
        simpa [List.cons_append] using
          pegEval_tokeq_self (G := cmlPEG) (.lparT) l0 (i1 ++ sfx)
      have htokR2 : PegEval cmlPEG (((.rparT, l1) :: i2) ++ sfx, tokeq .rparT)
          (.success (i2 ++ sfx) (mktokLf (.rparT, l1)) none) := by
        simpa [List.cons_append] using
          pegEval_tokeq_self (G := cmlPEG) (.rparT) l1 (i2 ++ sfx)
      have htail3 := peg_seql_single_success (G := cmlPEG) (pnt .nTyOp) id h2ext'
      have htail2 := peg_seql_cons_success (G := cmlPEG) (tokeq .rparT)
        [pnt .nTyOp] id htokR2 htail3
      have htail1 := peg_seql_cons_success (G := cmlPEG) (pnt .nTypeList2)
        [tokeq .rparT, pnt .nTyOp] id h1ext' htail2
      have hBext := peg_seql_cons_success (G := cmlPEG) (tokeq .lparT)
        [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp] (bindNT .nTbase)
        hlpB htail1
      have htailB : PegEval cmlPEG (i0 ++ sfx, choicelCml [nTbA2, nTbA3, nTbA4])
          (.success (i ++ sfx) r eo2) := by
        rw [peg_choicel_cons_success_iff]
        refine Or.inl ?_
        simpa [nTbA2, hr, heo2'] using hBext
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
        have hi0_lt : i.length < i0.length := by
          rw [hi0]
          simp
        have hfTok_orig : PegEval cmlPEG (i0, tokeq .lparT)
            (.failure l cmlPEG.tokFalse) := by
          rw [hi0]
          exact pegEval_tokeq_failure_ne (G := cmlPEG) .lparT
            (tk := tk) (l := l) (rest := i) hne_lpar
        have hfAorig := peg_seql_cons_failure_of_head (G := cmlPEG)
          (tokeq .lparT) [pnt .nType, tokeq .rparT] (bindNT .nTbase)
          hfTok_orig
        have hfEqA := peg_det_failure cmlPEG hAfail hfAorig
        simp only [PegResult.failure.injEq] at hfEqA
        obtain ⟨hfl1, hfe1⟩ := hfEqA
        have hfBorig := peg_seql_cons_failure_of_head (G := cmlPEG)
          (tokeq .lparT) [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
          (bindNT .nTbase) hfTok_orig
        have hfEqB := peg_det_failure cmlPEG hBfail hfBorig
        simp only [PegResult.failure.injEq] at hfEqB
        obtain ⟨hflB, hfeB⟩ := hfEqB
        have hfTok_ext : PegEval cmlPEG ((tk, l) :: (i ++ sfx), tokeq .lparT)
            (.failure l cmlPEG.tokFalse) :=
          pegEval_tokeq_failure_ne (G := cmlPEG) .lparT
            (tk := tk) (l := l) (rest := i ++ sfx) hne_lpar
        have hfAext0 : PegEval cmlPEG (i0 ++ sfx, nTbA1)
            (.failure l cmlPEG.tokFalse) := by
          rw [hi0]
          simpa [nTbA1, List.cons_append] using
            (peg_seql_cons_failure_of_head (G := cmlPEG) (tokeq .lparT)
              [pnt .nType, tokeq .rparT] (bindNT .nTbase)
              (by simpa [List.cons_append] using hfTok_ext))
        have hfBext0 : PegEval cmlPEG (i0 ++ sfx, nTbA2)
            (.failure l cmlPEG.tokFalse) := by
          rw [hi0]
          simpa [nTbA2, List.cons_append] using
            (peg_seql_cons_failure_of_head (G := cmlPEG) (tokeq .lparT)
              [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp] (bindNT .nTbase)
              (by simpa [List.cons_append] using hfTok_ext))
        have hfAext : PegEval cmlPEG (i0 ++ sfx, nTbA1)
            (.failure fl1 fe1) := by
          simpa [hfl1, hfe1] using hfAext0
        have hfBext : PegEval cmlPEG (i0 ++ sfx, nTbA2)
            (.failure flB feB) := by
          simpa [hflB, hfeB] using hfBext0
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
          have hfTok_orig : PegEval cmlPEG (i0, tokeq .lparT)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0]
            exact pegEval_tokeq_failure_ne (G := cmlPEG) .lparT
              (tk := tk) (l := l) (rest := rest) hne_lpar
          have hfAorig := peg_seql_cons_failure_of_head (G := cmlPEG)
            (tokeq .lparT) [pnt .nType, tokeq .rparT] (bindNT .nTbase)
            hfTok_orig
          have hfEqA := peg_det_failure cmlPEG hAfail hfAorig
          simp only [PegResult.failure.injEq] at hfEqA
          obtain ⟨hfl1, hfe1⟩ := hfEqA
          have hfBorig := peg_seql_cons_failure_of_head (G := cmlPEG)
            (tokeq .lparT) [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
            (bindNT .nTbase) hfTok_orig
          have hfEqB := peg_det_failure cmlPEG hBfail hfBorig
          simp only [PegResult.failure.injEq] at hfEqB
          obtain ⟨hflB, hfeB⟩ := hfEqB
          have hCfailOrig : PegEval cmlPEG (i0, nTbA3)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA3, peg_eval_tok_NONE]
            exact Or.inl ⟨(tk, l), rest, rfl, rfl, rfl, hty_false⟩
          have hfEqC := peg_det_failure cmlPEG hCfail hCfailOrig
          simp only [PegResult.failure.injEq] at hfEqC
          obtain ⟨hflC, hfeC⟩ := hfEqC
          have hfTok_ext : PegEval cmlPEG ((tk, l) :: (rest ++ sfx),
              tokeq .lparT) (.failure l cmlPEG.tokFalse) :=
            pegEval_tokeq_failure_ne (G := cmlPEG) .lparT
              (tk := tk) (l := l) (rest := rest ++ sfx) hne_lpar
          have hfAext0 : PegEval cmlPEG (i0 ++ sfx, nTbA1)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0]
            simpa [nTbA1, List.cons_append] using
              (peg_seql_cons_failure_of_head (G := cmlPEG) (tokeq .lparT)
                [pnt .nType, tokeq .rparT] (bindNT .nTbase)
                (by simpa [List.cons_append] using hfTok_ext))
          have hfBext0 : PegEval cmlPEG (i0 ++ sfx, nTbA2)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0]
            simpa [nTbA2, List.cons_append] using
              (peg_seql_cons_failure_of_head (G := cmlPEG) (tokeq .lparT)
                [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp] (bindNT .nTbase)
                (by simpa [List.cons_append] using hfTok_ext))
          have hCfailExt0 : PegEval cmlPEG (i0 ++ sfx, nTbA3)
              (.failure l cmlPEG.tokFalse) := by
            rw [hi0, nTbA3, peg_eval_tok_NONE]
            refine Or.inl ⟨(tk, l), rest ++ sfx, ?_, rfl, rfl, hty_false⟩
            simp
          have hfAext : PegEval cmlPEG (i0 ++ sfx, nTbA1)
              (.failure fl1 fe1) := by
            simpa [hfl1, hfe1] using hfAext0
          have hfBext : PegEval cmlPEG (i0 ++ sfx, nTbA2)
              (.failure flB feB) := by
            simpa [hflB, hfeB] using hfBext0
          have hCfailExt : PegEval cmlPEG (i0 ++ sfx, nTbA3)
              (.failure flC feC) := by
            simpa [hflC, hfeC] using hCfailExt0
          have hDext : PegEval cmlPEG (i0 ++ sfx, nTbA4)
              (.success (i ++ sfx) (bindNT .nTbase rty) none) := by
            rw [nTbA4]
            rw [peg_pegf_success_iff]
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

    Length note: HOL proves this in 175 lines. This module, including its
    per-nonterminal case lemmas, typed token and rule helpers, is about 960
    lines (about 5.5x) versus about 1470 lines before the shared `peg_step`
    simp set. The `nTbase` ordered-choice error bookkeeping is the largest
    remaining case and the main reason the ratio exceeds 3x. -/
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
  have hmem' : N ∈ TypeMonoSet := by
    simpa [TypeMonoSet] using hmem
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
      · exact typeMono_nTypeList2 i0 hbelow (by simp [TypeMonoSet])
      · exact typeMono_nTypeList1 i0 hbelow (by simp [TypeMonoSet])
      · exact typeMono_nType i0 hbelow (by simp [TypeMonoSet])
      · exact typeMono_nPType i0 hbelow (by simp [TypeMonoSet])
      · exact typeMono_nDType i0 hbelow (by simp [TypeMonoSet])
      · exact typeMono_nTbase i0 hbelow (by simp [TypeMonoSet])
  exact key (i0.length * 100 + ntRank (mkNT N)) i0 N le_rfl hmem' i r sfx eo
    hst hstx hpe

end Flapjack.CakeParser
