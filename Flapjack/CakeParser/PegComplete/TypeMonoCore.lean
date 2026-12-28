module

public import Flapjack.CakeParser.PegSimp
public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Shared rule-shape lemmas and side-condition tactics for type input
monotonicity in `cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

Hypotheses and goals are unfolded with the shared `peg_unfold` macro; the
`X sep Y` and `X (sep Y)?` rule shapes each have one lemma, and `mono_side`
closes the rank, stop-set and subset side conditions. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

def TypeMonoSet : Set Nonterminal :=
  {.nTypeList2, .nTypeList1, .nType, .nPType, .nDType, .nTbase}

def TypeMonoAt (N : Nonterminal) (i0 : List (Token × Locs)) : Prop :=
  N ∈ TypeMonoSet →
    ∀ (i : List (Token × Locs)) (r : List CmlPT) (sfx : List (Token × Locs))
      (eo : Option (Locs × List HolChar)),
      (i ≠ [] → (holHd i).1 ∈ stoppers N) →
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) →
      PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo) →
      PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id) (.success (i ++ sfx) r eo)

def TypeMonoBelow (N : Nonterminal) (i0 : List (Token × Locs)) : Prop :=
  ∀ (N' : Nonterminal) (i0' : List (Token × Locs)),
    i0'.length * 100 + ntRank (mkNT N') < i0.length * 100 + ntRank (mkNT N) →
      TypeMonoAt N' i0'

macro "mono_side" : tactic => `(tactic| (
  first
  | (simp [ntRank]
     done)
  | (simp [TypeMonoSet]
     done)
  | (intro hh
     cases hh.1
     done)
  | (intro t ht
     simp [stoppers] at ht ⊢
     tauto
     done)
  | (intro _
     simp [holHd, stoppers, firstSet_nTyOp]
     done)
  | (omega
     done)
  | (simp [stoppers, firstSet_nTyOp]
     done)))

theorem typeMeasure_lt_of_lt {N N' : Nonterminal}
    {i0 i1 : List (Token × Locs)} (hlt : i1.length < i0.length) :
    i1.length * 100 + ntRank (mkNT N') < i0.length * 100 + ntRank (mkNT N) := by
  have hN' : ntRank (mkNT N') ≤ 16 := by
    cases N'
    all_goals simp [ntRank]
  have h : i1.length * 100 < i0.length * 100 :=
    Nat.mul_lt_mul_of_pos_right hlt (by decide)
  omega

theorem typeMeasure_lt_of_le {N N' : Nonterminal}
    {i0 i1 : List (Token × Locs)} (hN : ntRank (mkNT N') < ntRank (mkNT N))
    (hle : i1.length ≤ i0.length) :
    i1.length * 100 + ntRank (mkNT N') < i0.length * 100 + ntRank (mkNT N) := by
  have h : i1.length * 100 ≤ i0.length * 100 := Nat.mul_le_mul_right 100 hle
  omega

theorem firstSet_nTyOp_facts {tk : Token}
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

theorem ntTyOp_head_facts (i0 : List (Token × Locs))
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

theorem typeMono_fixedSep {Head Inner N : Nonterminal} {sep : Token}
    (hmemHead : Head ∈ TypeMonoSet) (hmemInner : Inner ∈ TypeMonoSet)
    (hsubInner : stoppers N ⊆ stoppers Inner)
    (hsepHead : sep ∈ stoppers Head)
    (hrankHead : ntRank (mkNT Head) < ntRank (mkNT N))
    (hnotHead : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hlook : cmlPEG.rules.lookup (mkNT N) =
      some (seqlCml [pnt Head, tokeq sep, pnt Inner] (bindNT N)))
    (i0 : List (Token × Locs)) (ih : TypeMonoBelow N i0) :
    TypeMonoAt N i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := peg_nt_rule_eval hlook h
  simp [peg_step] at hpe
  obtain ⟨rh, i1, l, ⟨eo1, h1⟩, rt, ⟨eo2, h2⟩, heo, hr⟩ := hpe
  apply peg_nt_of_rule hlook
  simp [peg_step]
  have hst_head : ((sep, l) :: i1) ≠ [] →
      (holHd ((sep, l) :: i1)).1 ∈ stoppers Head := by
    intro _
    simpa [holHd] using hsepHead
  have h1ext := ih Head i0 (typeMeasure_lt_of_le hrankHead le_rfl) hmemHead
    ((sep, l) :: i1) rh sfx eo1 hst_head (fun hh => by cases hh.1) h1
  have hst_inner : i ≠ [] → (holHd i).1 ∈ stoppers Inner :=
    fun hne => hsubInner (hst hne)
  have hstx_inner : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers Inner :=
    fun hh => hsubInner (hstx hh)
  have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT Head) id) i0
    ((sep, l) :: i1) rh eo1 hnotHead h1
  have hi1_lt : i1.length < i0.length := by
    simp only [List.length_cons] at hlt
    omega
  have h2ext := ih Inner i1 (typeMeasure_lt_of_lt hi1_lt) hmemInner i rt sfx eo2
    hst_inner hstx_inner h2
  refine ⟨rh, i1 ++ sfx, l, ⟨eo1, ?_⟩, rt, ⟨eo2, ?_⟩, heo, hr⟩
  · simpa [List.cons_append] using h1ext
  · exact h2ext

theorem typeMono_nTypeList2 (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTypeList2 i0) : TypeMonoAt .nTypeList2 i0 :=
  typeMono_fixedSep (Head := .nType) (Inner := .nTypeList1) (N := .nTypeList2)
    (sep := .commaT)
    (hmemHead := by mono_side) (hmemInner := by mono_side)
    (hsubInner := by mono_side) (hsepHead := by mono_side)
    (hrankHead := by mono_side)
    (hnotHead := notPeg0_nType)
    (hlook := by simpa [nTypeList2Rule_unfold] using cmlPEG_rules_nTypeList2)
    i0 ih

theorem typeMono_trySep {Head N : Nonterminal} {sep : Token}
    (hmemHead : Head ∈ TypeMonoSet)
    (hsub : stoppers N ⊆ stoppers Head)
    (hsepHead : sep ∈ stoppers Head)
    (hsepNot : sep ∉ stoppers N)
    (hrank : ntRank (mkNT Head) < ntRank (mkNT N))
    (hnotHead : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hlook : cmlPEG.rules.lookup (mkNT N) =
      some (seqlCml [pnt Head, tryCml (seqlCml [tokeq sep, pnt N] id)]
        (bindNT N)))
    (i0 : List (Token × Locs)) (ih : TypeMonoBelow N i0) :
    TypeMonoAt N i0 := by
  intro hmemN i r sfx eo hst hstx h
  have hpe := peg_nt_rule_eval hlook h
  simp [peg_step] at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, rt, ⟨eot, htry⟩, heo, hr⟩ := hpe
  apply peg_nt_of_rule hlook
  simp [peg_step]
  rcases htry with ⟨fl, fe, _hin, hi_eq, hrt0, _heot⟩ |
    ⟨i2, l, hi1, rt2, ⟨eo2, hnt1⟩, _heot, hrt_eq⟩
  · have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers N := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi_eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi_eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N := by
      intro hh
      exact hstx ⟨by simpa [hi_eq] using hh.1, hh.2⟩
    have h1ext := ih Head i0 (typeMeasure_lt_of_le hrank le_rfl) hmemHead
      i1 rh sfx eo1 (fun hne => hsub (hst1 hne))
      (fun hh => hsub (hstx1 hh)) h1
    obtain ⟨fl', fe', htf⟩ := peg_tokeq_fail_of_stopper i sfx hst hstx hsepNot
    have htf1 : PegEval cmlPEG (i1 ++ sfx, tokeq sep) (.failure fl' fe') := by
      simpa [hi_eq] using htf
    have htf1' := htf1
    rw [pegEval_tokeq_failure] at htf1'
    have htf1'' : (∃ a, (∃ x, i1 ++ sfx = (a, fl') :: x) ∧ a ≠ sep ∧
        fe' = cmlPEG.tokFalse) ∨
        (i1 ++ sfx = [] ∧ fl' = eof ∧ fe' = cmlPEG.tokEof) := by
      rcases htf1' with ⟨⟨a, b⟩, rest, hcons, hne, hfl, hfe⟩ | hnil
      · refine Or.inl ⟨a, ⟨rest, ?_⟩, ?_, hfe⟩
        · rw [hcons]
          simp [hfl]
        · simpa using hne
      · exact Or.inr hnil
    refine ⟨i1 ++ sfx, rh, ⟨eo1, h1ext⟩, rt, ⟨some (fl', fe'), ?_⟩, heo, hr⟩
    refine Or.inl ⟨fl', fe', Or.inl htf1'', ?_, hrt0, rfl⟩
    simp [hi_eq]
  · subst i1
    have hst_head : ((sep, l) :: i2) ≠ [] →
        (holHd ((sep, l) :: i2)).1 ∈ stoppers Head := by
      intro _
      simpa [holHd] using hsepHead
    have h1ext := ih Head i0 (typeMeasure_lt_of_le hrank le_rfl) hmemHead
      ((sep, l) :: i2) rh sfx eo1 hst_head (fun hh => by cases hh.1) h1
    have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT Head) id) i0
      ((sep, l) :: i2) rh eo1 hnotHead h1
    have hi2_lt : i2.length < i0.length := by
      simp only [List.length_cons] at hlt
      omega
    have hnt1ext := ih N i2 (typeMeasure_lt_of_lt hi2_lt) hmemN i rt2 sfx eo2
      hst hstx hnt1
    refine ⟨((sep, l) :: i2) ++ sfx, rh, ⟨eo1, h1ext⟩, rt, ⟨none, ?_⟩,
      heo, hr⟩
    refine Or.inr ⟨i2 ++ sfx, l, ?_, rt2, ⟨eo2, hnt1ext⟩, rfl, hrt_eq⟩
    rw [List.cons_append]

theorem typeMono_nTypeList1 (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTypeList1 i0) : TypeMonoAt .nTypeList1 i0 :=
  typeMono_trySep (Head := .nType) (N := .nTypeList1) (sep := .commaT)
    (hmemHead := by mono_side) (hsub := by mono_side)
    (hsepHead := by mono_side) (hsepNot := by mono_side)
    (hrank := by mono_side) (hnotHead := notPeg0_nType)
    (hlook := by simpa [nTypeList1Rule_unfold] using cmlPEG_rules_nTypeList1)
    i0 ih

theorem typeMono_nType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nType i0) : TypeMonoAt .nType i0 :=
  typeMono_trySep (Head := .nPType) (N := .nType) (sep := .arrowT)
    (hmemHead := by mono_side) (hsub := by mono_side)
    (hsepHead := by mono_side) (hsepNot := by mono_side)
    (hrank := by mono_side) (hnotHead := notPeg0_nPType)
    (hlook := by simpa [nTypeRule_unfold] using cmlPEG_rules_nType)
    i0 ih

theorem typeMono_nPType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nPType i0) : TypeMonoAt .nPType i0 :=
  typeMono_trySep (Head := .nDType) (N := .nPType) (sep := .starT)
    (hmemHead := by mono_side) (hsub := by mono_side)
    (hsepHead := by mono_side) (hsepNot := by mono_side)
    (hrank := by mono_side) (hnotHead := notPeg0_nDType)
    (hlook := by simpa [nPTypeRule_unfold] using cmlPEG_rules_nPType)
    i0 ih

theorem typeMono_nDType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nDType i0) : TypeMonoAt .nDType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := h
  peg_unfold at hpe
  obtain ⟨i1, rh, ⟨eo1, h1⟩, ptsList, ⟨eo2, eo3, hlist⟩, heo, hr⟩ := hpe
  peg_unfold
  have h1ext := ih .nTbase i0 (typeMeasure_lt_of_le (by mono_side) le_rfl)
    (by mono_side) i1 rh sfx eo1
    (fun _ => by simp [stoppers]) (fun _ => by simp [stoppers]) h1
  have hlist' : PegEvalList cmlPEG (i1, .nt (mkNT .nTyOp) id)
      (i, ptsList, (eo2, eo3)) := by
    simpa using hlist
  obtain ⟨res', hlist_ext⟩ :=
    nTyOplist_input_monotone ptsList (eo2, eo3) i1 i sfx hlist' hstx
  refine ⟨i1 ++ sfx, rh, ⟨eo1, h1ext⟩, ptsList, ⟨res'.1, res'.2, ?_⟩,
    heo, hr⟩
  simpa using hlist_ext

end Flapjack.CakeParser
