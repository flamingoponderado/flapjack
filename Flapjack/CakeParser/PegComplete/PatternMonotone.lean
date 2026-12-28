module

public import Flapjack.CakeParser.PegComplete.PatternMonoCore
public import Flapjack.CakeParser.PegComplete.PatternMonoCases
public import Flapjack.CakeParser.PegComplete.TypeMonotone

@[expose] public section

/-! Success and list cases of `Pattern_input_monotone0`
(`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`).  Rule shapes and
side-condition facts are shared with `PatternMonoCore`; the assembling
well-founded induction and the tagged declaration live below. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private theorem patternMono_trySep {Head Tail N : Nonterminal} {sep : Token}
    (hmemHead : Head ∈ PatternMonoSet)
    (hsub : stoppers N ⊆ stoppers Head)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepHead : sep ∈ stoppers Head) (hsepNot : sep ∉ stoppers N)
    (hrank : ntRank (mkNT Head) < ntRank (mkNT N))
    (hnotHead : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hlook : cmlPEG.rules.lookup (mkNT N) =
      some (seqlCml [pnt Head, tryCml (seqlCml [tokeq sep, pnt Tail] id)]
        (bindNT N)))
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow N i0 false rlist)
    (tailMono : ∀ (i2 i : List (Token × Locs)) (r : List CmlPT)
      (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs)),
      i2.length < i0.length →
      (i ≠ [] → (holHd i).1 ∈ stoppers Tail) →
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail) →
      PegEval cmlPEG (i2, pnt Tail) (.success i r eo) →
      PegEval cmlPEG (i2 ++ sfx, pnt Tail) (.success (i ++ sfx) r eo)) :
    PatternSuccClause N i0 := by
  intro _hmemN i r sfx eo hst hstx h
  have hHead : PegSuccExt cmlPEG i0 sfx (StopCondition Head sfx) (pnt Head) := by
    intro i1 r1 eo1 hstop hpe
    exact ih.succ (N' := Head) (i0' := i0) (patKeyLt_of_same_rank_lt hrank)
      hmemHead i1 r1 sfx eo1 hstop.1 hstop.2 hpe
  exact trySep_succ hsub hsubTail hsepHead hsepNot hnotHead hlook i0 sfx
    i r eo hst hstx hHead tailMono h

private theorem patternMono_nPatternList
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPatternList i0 false rlist) :
    PatternSuccClause .nPatternList i0 :=
  patternMono_trySep (Head := .nPattern) (Tail := .nPatternList)
    (N := .nPatternList) (sep := .commaT)
    (hmemHead := by pattern_side)
    (hsub := stoppers_nPatternList_subset_nPattern)
    (hsubTail := subset_rfl)
    (hsepHead := comma_mem_stoppers_nPattern)
    (hsepNot := comma_notin_stoppers_nPatternList)
    (hrank := by pattern_side)
    (hnotHead := notPeg0_nPattern)
    (hlook := by simpa [nPatternListRule_unfold] using cmlPEG_rules_nPatternList)
    i0 rlist ih (fun i2 i r eo sfx hlen hst hstx hpe =>
      ih.succ (N' := .nPatternList) (i0' := i2)
        (patKeyLt_of_input_lt hlen) (by simp [PatternMonoSet]) i r sfx eo
        hst hstx hpe)

private theorem patternMono_nPattern
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPattern i0 false rlist) :
    PatternSuccClause .nPattern i0 :=
  patternMono_trySep (Head := .nPas) (Tail := .nType)
    (N := .nPattern) (sep := .colonT)
    (hmemHead := by pattern_side)
    (hsub := stoppers_nPattern_subset_nPas)
    (hsubTail := stoppers_nPattern_subset_nType)
    (hsepHead := colon_mem_stoppers_nPas)
    (hsepNot := colon_notin_stoppers_nPattern)
    (hrank := by pattern_side)
    (hnotHead := notPeg0_nPas)
    (hlook := by simpa [nPatternRule_unfold] using cmlPEG_rules_nPattern)
    i0 rlist ih (fun i2 i r eo sfx _ hst hstx hpe =>
      type_input_monotone .nType i2 i r sfx eo
        ⟨by simp, hst, hstx, hpe⟩)

private theorem patternMono_nPcons
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPcons i0 false rlist) :
    PatternSuccClause .nPcons i0 :=
  patternMono_trySep (Head := .nPapp) (Tail := .nPcons)
    (N := .nPcons) (sep := .symbolT (ofString "::"))
    (hmemHead := by pattern_side)
    (hsub := stoppers_nPcons_subset_nPapp)
    (hsubTail := subset_rfl)
    (hsepHead := symbol_cons_mem_stoppers_nPapp)
    (hsepNot := symbol_cons_notin_stoppers_nPcons)
    (hrank := by pattern_side)
    (hnotHead := notPeg0_nPapp)
    (hlook := by simpa [nPconsRule_unfold] using cmlPEG_rules_nPcons)
    i0 rlist ih (fun i2 i r eo sfx hlen hst hstx hpe =>
      ih.succ (N' := .nPcons) (i0' := i2)
        (patKeyLt_of_input_lt hlen) (by simp [PatternMonoSet]) i r sfx eo
        hst hstx hpe)

private theorem patternMono_nV
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (_ih : PatternMonoBelow .nV i0 false rlist) :
    PatternSuccClause .nV i0 := by
  intro _hmem i r sfx eo _hst _hstx h
  exact nV_input_monotone i0 i r eo sfx h

private theorem patternMono_list
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPbase i0 true rlist) :
    PatternListClause i0 rlist := by
  intro i l sfx res hst hstx hlist
  have hbase : PatternSuccClause .nPbase i0 := by
    have hAt := ih .nPbase i0 false rlist patKeyLt_of_bool_false
    exact hAt.1 rfl
  have hmono : ∀ (j : List (Token × Locs)),
      (j.length < i0.length ∨ j = i0) →
      ∀ (k : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r eo) →
        PegEval cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
          (.success (k ++ sfx) r eo) := by
    intro j hj k r eo hpe
    have hsucc : PatternSuccClause .nPbase j := by
      rcases hj with hlt | rfl
      · have hAt := ih .nPbase j false rlist (patKeyLt_of_input_lt hlt)
        exact hAt.1 rfl
      · exact hbase
    exact hsucc (by simp [PatternMonoSet]) k r sfx eo
      (fun _ => by simp [stoppers]) (fun _ => by simp [stoppers]) hpe
  have hPres : ∀ (j k : List (Token × Locs)) (r : List CmlPT)
      (eo : Option (Locs × List HolChar)),
      (j.length < i0.length ∨ j = i0) →
      PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r eo) →
      (k.length < i0.length ∨ k = i0) := by
    intro j k r eo hj hpe
    rcases hj with hlt | rfl
    · left
      have hdec := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id)
        j k r eo notPeg0_nPbase hpe
      omega
    · left
      have hdec := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id)
        j k r eo notPeg0_nPbase hpe
      simpa using hdec
  exact pegEvalList_nPbase_append sfx (fun j => j.length < i0.length ∨ j = i0)
    hmono hPres i0 i rlist (l, res) (Or.inr rfl) hst hstx hlist

private theorem patternMono_nPapp
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPapp i0 false rlist) :
    PatternSuccClause .nPapp i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hrule := peg_nt_rule_eval cmlPEG_rules_nPapp h
  rw [nPappRule_unfold] at hrule
  rw [peg_choicel_cons_success_iff] at hrule
  rcases hrule with hfirst | ⟨eo2, fl1, fe1, hfail1, htail, heo_eq⟩
  · have hstNotIn : i ≠ [] →
        (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      intro hne
      have hmem := hst hne
      rw [stoppers_nPapp_eq] at hmem
      simpa [Set.mem_compl_iff] using hmem
    have hstxNotIn : i = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      intro hh
      have hmem := hstx hh
      rw [stoppers_nPapp_eq] at hmem
      simpa [Set.mem_compl_iff] using hmem
    have hmono : ∀ (j : List (Token × Locs)), j.length < i0.length →
        ∀ (k : List (Token × Locs)) (r' : List CmlPT)
          (eo' : Option (Locs × List HolChar)),
          PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r' eo') →
          PegEval cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
            (.success (k ++ sfx) r' eo') := by
      intro j hj k r' eo' hpe
      exact ih.succ (N' := .nPbase) (i0' := j)
        (patKeyLt_of_input_lt hj) (by simp [PatternMonoSet]) k r' sfx eo'
        (fun _ => by simp [stoppers]) (fun _ => by simp [stoppers]) hpe
    have hpres : ∀ (j k : List (Token × Locs)) (r' : List CmlPT)
        (eo' : Option (Locs × List HolChar)), j.length < i0.length →
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r' eo') →
        k.length < i0.length := by
      intro j k r' eo' hj hpe
      have hdec := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id)
        j k r' eo' notPeg0_nPbase hpe
      omega
    have hfirstExt := nPappFirstAlt_succ_result i0 sfx i r eo
      hstNotIn hstxNotIn hmono hpres hfirst
    apply peg_nt_of_rule cmlPEG_rules_nPapp
    rw [nPappRule_unfold, peg_choicel_cons_success_iff]
    exact Or.inl hfirstExt
  · rw [peg_choicel_cons_success_iff] at htail
    rcases htail with hsecond | ⟨_, _, _, _, hnilChoice, _⟩
    · rw [peg_pegf_success_iff] at hsecond
      obtain ⟨rp, eop, hnPbase, hr2, heo2⟩ := hsecond
      have hfirstFailExt := nPappFirstAlt_fail_append (sfx := sfx) hfail1 hnPbase
      have hnPbaseExt : PegEval cmlPEG (i0 ++ sfx, pnt .nPbase)
          (.success (i ++ sfx) rp eop) := by
        have hsucc := ih.succ (N' := .nPbase) (i0' := i0)
          (patKeyLt_of_same_rank_lt (by pattern_side))
          (by simp [PatternMonoSet])
        simpa [pnt] using hsucc i rp sfx eop (fun _ => by simp [stoppers])
          (fun _ => by simp [stoppers]) (by simpa [pnt] using hnPbase)
      have hsecondExt : PegEval cmlPEG (i0 ++ sfx,
          pegfCml (pnt .nPbase) (bindNT .nPapp))
          (.success (i ++ sfx) r none) := by
        rw [peg_pegf_success_iff]
        exact ⟨rp, eop, by simpa [pnt] using hnPbaseExt, hr2, rfl⟩
      have htailExt : PegEval cmlPEG (i0 ++ sfx,
          choicelCml [pegfCml (pnt .nPbase) (bindNT .nPapp)])
          (.success (i ++ sfx) r none) :=
        (peg_choicel_cons_success_iff cmlPEG (i0 ++ sfx)
          (pegfCml (pnt .nPbase) (bindNT .nPapp)) []
          (i ++ sfx) r none).mpr (Or.inl hsecondExt)
      have heo_eq' : eo = optmax maxErr (some (fl1, fe1)) none := by
        simpa [heo2] using heo_eq
      apply peg_nt_of_rule cmlPEG_rules_nPapp
      rw [nPappRule_unfold, peg_choicel_cons_success_iff]
      exact Or.inr ⟨none, fl1, fe1, hfirstFailExt, htailExt, heo_eq'⟩
    · simp [peg_choicel_nil_success_iff] at hnilChoice

private theorem patternMono_nPas
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPas i0 false rlist) :
    PatternSuccClause .nPas i0 := by
  intro _hmem i r sfx eo hst hstx h
  refine nPas_succ i0 sfx i r eo hst hstx ?_ ?_ h
  · intro i2 rc eo2 h2 h2x hp
    have hsucc := ih.succ (N' := .nPcons) (i0' := i0)
      (patKeyLt_of_same_rank_lt (by pattern_side))
      (by simp [PatternMonoSet])
    simpa [pnt] using hsucc i2 rc sfx eo2 h2 h2x (by simpa [pnt] using hp)
  · intro iV hiV_lt i2 rc eo2 h2 h2x hp
    have hsucc := ih.succ (N' := .nPcons) (i0' := iV)
      (patKeyLt_of_input_lt hiV_lt) (by simp [PatternMonoSet])
    simpa [pnt] using hsucc i2 rc sfx eo2 h2 h2x (by simpa [pnt] using hp)

private theorem patternMono_nPbase
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPbase i0 false rlist) :
    PatternSuccClause .nPbase i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hrule := peg_nt_rule_eval cmlPEG_rules_nPbase h
  rw [nPbaseRule_unfold] at hrule
  rw [peg_pegf_success_iff] at hrule
  obtain ⟨r0, eo0, hchoice, hr, heo⟩ := hrule
  cases i0 with
  | nil =>
    have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id)
      [] i r eo notPeg0_nPbase (by simpa using h)
    simp at hlt
  | cons hd rest =>
    obtain ⟨tk, l⟩ := hd
    have finish : (∃ eo', PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
        choicelCml [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList), tokeq .rbrackT] id,
          seqlCml [tokeq .opT, pnt .nOpID] id])
        (.success (i ++ sfx) r0 eo')) →
        PegEval cmlPEG (((tk, l) :: rest) ++ sfx, .nt (mkNT .nPbase) id)
          (.success (i ++ sfx) r eo) := by
      intro hc
      obtain ⟨eo', hc'⟩ := hc
      apply peg_nt_of_rule cmlPEG_rules_nPbase
      rw [nPbaseRule_unfold, peg_pegf_success_iff]
      exact ⟨r0, eo', hc', hr, heo⟩
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA1 | ⟨eoA2, _, _, _, hchoice, _⟩
    · have haExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx, pnt .nV)
          (.success (i ++ sfx) r0 eo0) := by
        simpa [pnt] using nV_input_monotone ((tk, l) :: rest) i r0 eo0 sfx
          (by simpa [pnt] using hA1)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG [] (pnt .nV) _ ?_ haExt
      intro b hb
      simp at hb
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA2 | ⟨_, _, _, _, hchoice, _⟩
    · have htkCtor : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] := by
        have hmem : (.nt (mkNT .nConstructorName) id) ∈ Gexprs cmlPEG := by ntsMem
        exact peg_respects_firstSets' eoA2 r0 i (mkNT .nConstructorName) rest l tk
          ⟨by simpa [pnt] using hA2, hmem, notPeg0_nConstructorName⟩
      have haExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
          pnt .nConstructorName) (.success (i ++ sfx) r0 eoA2) := by
        simpa [pnt] using nConstructorName_input_monotone ((tk, l) :: rest)
          i r0 eoA2 sfx (by simpa [pnt] using hA2)
      have hpre : ∀ b ∈ ([pnt .nV] : List CmlRule), ∃ fl fe,
          PegEval cmlPEG (((tk, l) :: rest) ++ sfx, b) (.failure fl fe) := by
        intro b hb
        simp only [List.mem_singleton] at hb
        subst b
        exact nV_fail_of_notin (ctor_head_notin_nV htkCtor)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG [pnt .nV]
        (pnt .nConstructorName) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA3 | ⟨_, _, _, _, hchoice, _⟩
    · obtain ⟨hP, hi, hr0, haExt⟩ :=
        tok_list_success_append (p := isInt) (f := mktokLf) hA3
      obtain ⟨hnotV, hnotC, _, hStr, hChar, _, _, _⟩ := isInt_head_facts hP
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName] : List CmlRule),
          ∃ fl fe, PegEval cmlPEG (((tk, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl
        all_goals pattern_alt_fail (tk) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName] (.tok isInt mktokLf) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA4 | ⟨_, _, _, _, hchoice, _⟩
    · obtain ⟨hP, hi, hr0, haExt⟩ :=
        tok_list_success_append (p := isString) (f := mktokLf) hA4
      obtain ⟨hnotV, hnotC, _, hInt, hChar, _, _, _⟩ := isString_head_facts hP
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
          .tok isInt mktokLf] : List CmlRule), ∃ fl fe,
          PegEval cmlPEG (((tk, l) :: rest) ++ sfx, b) (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        all_goals pattern_alt_fail (tk) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf]
        (.tok isString mktokLf) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA5 | ⟨eoA6, _, _, _, hchoice, _⟩
    · obtain ⟨hP, hi, hr0, haExt⟩ :=
        tok_list_success_append (p := isCharT) (f := mktokLf) hA5
      obtain ⟨hnotV, hnotC, _, hInt, hStr, _, _, _⟩ := isCharT_head_facts hP
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName,
          .tok isInt mktokLf, .tok isString mktokLf] : List CmlRule),
          ∃ fl fe, PegEval cmlPEG (((tk, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl
        all_goals pattern_alt_fail (tk) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf] (.tok isCharT mktokLf) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA6 | ⟨eoA7, _, _, _, hchoice, _⟩
    · have htkP : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] := by
        have hmem : (.nt (mkNT .nPtuple) id) ∈ Gexprs cmlPEG := by ntsMem
        exact peg_respects_firstSets' eoA6 r0 i (mkNT .nPtuple) rest l tk
          ⟨by simpa [pnt] using hA6, hmem, notPeg0_nPtuple⟩
      have htk_eq : tk = .lparT := by
        simpa [firstSet_nPtuple] using htkP
      have haExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx, pnt .nPtuple)
          (.success (i ++ sfx) r0 eoA6) := by
        have hsucc := ih.succ (N' := .nPtuple) (i0' := (tk, l) :: rest)
          (patKeyLt_of_same_rank_lt (by pattern_side))
          (by simp [PatternMonoSet])
        exact hsucc i r0 sfx eoA6 (fun _ => by simp [stoppers])
          (fun _ => by simp [stoppers]) (by simpa [pnt] using hA6)
      subst tk
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf] : List CmlRule),
          ∃ fl fe, PegEval cmlPEG (((.lparT, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        all_goals pattern_alt_fail (.lparT) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf] (pnt .nPtuple) _
        hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA7 | ⟨_, _, _, _, hchoice, _⟩
    · change PegEval cmlPEG (((tk, l) :: rest),
        .tok (fun x : Token => decide (x = .underbarT)) mktokLf)
        (.success i r0 eoA7) at hA7
      obtain ⟨hP, hi, hr0, haExt⟩ :=
        tok_list_success_append (p := fun x : Token => decide (x = .underbarT))
          (f := mktokLf) hA7
      have htk_eq : tk = .underbarT := of_decide_eq_true hP
      subst tk
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple] :
          List CmlRule), ∃ fl fe,
          PegEval cmlPEG (((.underbarT, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
        all_goals pattern_alt_fail (.underbarT) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple]
        (tokeq .underbarT) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA8 | ⟨_, _, _, _, hchoice, _⟩
    · rw [pegEval_seqlCml_cons_some] at hA8
      obtain ⟨i1, rhB, rtB, eo1B, hlbrack, hBrest, hrB⟩ := hA8
      have hlbrackOrig := hlbrack
      rw [pegEval_tokeq_success] at hlbrackOrig
      obtain ⟨ll, restl, hilb, hilb_tail, hrlb, heolb⟩ := hlbrackOrig
      have hconsB := (List.cons.injEq _ _ _ _).mp hilb
      obtain ⟨hpairB, hrestB⟩ := hconsB
      obtain ⟨htk_eq, hl_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpairB
      have hi1_rest : i1 = rest := hilb_tail.trans hrestB.symm
      have hrhB : rhB = mktokLf (.lbrackT, l) := by
        simpa [hl_eq] using hrlb
      subst tk
      have hi1_lt : i1.length < ((.lbrackT, l) :: rest).length := by
        rw [hi1_rest]
        simp
      have hmono : ∀ (j : List (Token × Locs)),
          j.length < ((.lbrackT, l) :: rest).length →
          ∀ (i r eo), StopCondition .nPatternList sfx i →
            PegEval cmlPEG (j, pnt .nPatternList) (.success i r eo) →
            PegEval cmlPEG (j ++ sfx, pnt .nPatternList)
              (.success (i ++ sfx) r eo) := by
        intro j hj i r eo hstop hpat
        exact ih.succ (N' := .nPatternList) (i0' := j)
          (patKeyLt_of_input_lt hj) (by simp [PatternMonoSet]) i r sfx eo
          hstop.1 hstop.2 hpat
      obtain ⟨eoH, hBrestExt⟩ := try_pnt_tokeq_succ_result
        (N := .nPatternList) (t := .rbrackT)
        (base := (.lbrackT, l) :: rest) (i1 := i1) (sfx := sfx)
        notPeg0_nPatternList mem_Gexprs_nPatternList
        rbrack_notin_firstSet_nPatternList
        rbrack_mem_stoppers_nPatternList hmono hi1_lt i rtB _ hBrest
      obtain ⟨eol, hlbrackExt⟩ :=
        (pegSuccResultExt_tokeq (G := cmlPEG) (P := fun _ => True)
          (i0 := (.lbrackT, l) :: rest) (sfx := sfx) (t := .lbrackT))
          i1 rhB eo1B trivial hlbrack
      have haExt : PegEval cmlPEG (((.lbrackT, l) :: rest) ++ sfx,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
            tokeq .rbrackT] id) (.success (i ++ sfx) r0 eoH) := by
        rw [pegEval_seqlCml_cons_some]
        exact ⟨i1 ++ sfx, rhB, rtB, eol, hlbrackExt, hBrestExt,
          by simpa using hrB⟩
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT] : List CmlRule), ∃ fl fe,
          PegEval cmlPEG (((.lbrackT, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals pattern_alt_fail (.lbrackT) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT]
        (seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA9 | ⟨_, _, _, _, hnilChoice, _⟩
    · have htk_op : tk = .opT := by
        have hA9' := hA9
        rw [pegEval_seqlCml_cons_some] at hA9'
        obtain ⟨_, _, _, _, hop, _, _⟩ := hA9'
        rw [pegEval_tokeq_success] at hop
        obtain ⟨_, _, hi, _, _, _⟩ := hop
        obtain ⟨hp, _⟩ := (List.cons.injEq _ _ _ _).mp hi
        exact (Prod.mk.injEq _ _ _ _).mp hp |>.1
      have haExtRes : PegSuccResultExt cmlPEG ((tk, l) :: rest) sfx
          (fun _ => True) (seqlCml [tokeq .opT, pnt .nOpID] id) := by
        refine pegSuccResultExt_seql_cons (G := cmlPEG)
          (i0 := (tk, l) :: rest) (sfx := sfx) (P := fun _ => True)
          (Q := fun _ => True) (h := tokeq .opT) (t := [pnt .nOpID])
          (f := id) ?_ ?_ ?_
        · exact pegSuccResultExt_tokeq cmlPEG
        · intro _ _ _ _
          exact trivial
        · intro i1 r1 eo1 _
          exact pegSuccResultExt_seql_single
            (pegSuccResultExt_of_pointwise (fun i r eo hpe => by
              simpa [pnt] using nOpID_input_monotone i1 i r eo sfx
                (by simpa [pnt] using hpe)))
      obtain ⟨eo', haExt⟩ := haExtRes i r0 _ trivial hA9
      subst tk
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
            tokeq .rbrackT] id] : List CmlRule), ∃ fl fe,
          PegEval cmlPEG (((.opT, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        all_goals pattern_alt_fail (.opT) (l) (rest ++ sfx)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
            tokeq .rbrackT] id]
        (seqlCml [tokeq .opT, pnt .nOpID] id) _ hpre haExt
    · simp [peg_choicel_nil_success_iff] at hnilChoice

private theorem patternMono_nPtuple
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPtuple i0 false rlist) :
    PatternSuccClause .nPtuple i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := peg_nt_rule_eval cmlPEG_rules_nPtuple h
  rw [nPtupleRule_unfold] at hpe
  rw [peg_choicel_cons_success_iff] at hpe
  rcases hpe with h1 | ⟨eo2, fl1, fe1, hfail1, htail, heo_eq⟩
  · have h1ext := tokeq_seql_two_succ i0 sfx i r eo h1
    apply peg_nt_of_rule cmlPEG_rules_nPtuple
    rw [nPtupleRule_unfold, peg_choicel_cons_success_iff]
    exact Or.inl h1ext
  · rw [peg_choicel_cons_success_iff] at htail
    rcases htail with h2 | ⟨_, _, _, _, hnilChoice, _⟩
    · have heo2 : eo2 = none := pegEval_seqlCml_success_error_none h2
      have hfail1Ext := ptupleAlt1_fail_append (sfx := sfx) hfail1 h2
      have hmono : ∀ (j : List (Token × Locs)), j.length < i0.length →
          ∀ (i r eo), StopCondition .nPatternList sfx i →
            PegEval cmlPEG (j, pnt .nPatternList) (.success i r eo) →
            PegEval cmlPEG (j ++ sfx, pnt .nPatternList)
              (.success (i ++ sfx) r eo) := by
        intro j hj i r eo hstop hpat
        exact ih.succ (N' := .nPatternList) (i0' := j)
          (patKeyLt_of_input_lt hj) (by simp [PatternMonoSet]) i r sfx eo
          hstop.1 hstop.2 hpat
      obtain ⟨eo2', h2ext⟩ := tokeq_pnt_tokeq_seql_succ_result
        (N := .nPatternList) (t1 := .lparT) (t2 := .rparT) i0 sfx i r eo2
        rpar_mem_stoppers_nPatternList hmono h2
      have heo2' : eo2' = none := pegEval_seqlCml_success_error_none h2ext
      have h2ext' : PegEval cmlPEG (i0 ++ sfx,
          seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT]
            (bindNT .nPtuple)) (.success (i ++ sfx) r none) := by
        simpa [heo2'] using h2ext
      have htailExt : PegEval cmlPEG (i0 ++ sfx, choicelCml
          [seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT]
            (bindNT .nPtuple)]) (.success (i ++ sfx) r none) :=
        (peg_choicel_cons_success_iff cmlPEG (i0 ++ sfx)
          (seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT]
            (bindNT .nPtuple)) [] (i ++ sfx) r none).mpr (Or.inl h2ext')
      have heo_eq' : eo = optmax maxErr (some (fl1, fe1)) none := by
        simpa [heo2] using heo_eq
      apply peg_nt_of_rule cmlPEG_rules_nPtuple
      rw [nPtupleRule_unfold, peg_choicel_cons_success_iff]
      exact Or.inr ⟨none, fl1, fe1, hfail1Ext, htailExt, heo_eq'⟩
    · simp [peg_choicel_nil_success_iff] at hnilChoice

/-- Original `Pattern_input_monotone0` (`pegCompleteScript.sml:1363`,
    source-local): the well-founded induction assembling the eight pattern
    nonterminal success/list cases.

    Length note: HOL proves this in 281 lines. Lean totals 1,521 lines across
    `PatternMonotone` (640), `PatternMonoCore` (154) and the pattern-specific
    helpers `PatternMonoCases` (727), about 5.4x. Separately, the generic
    ordered-choice, sequence, token, try and `trySep` closure lemmas live in
    `PegExt` (505 lines) and are shared with completeness. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml"
  "Pattern_input_monotone0"]
theorem pattern_input_monotone0
    (N : Nonterminal) (i0 : List (Token × Locs))
    (rlist : List (List CmlPT)) (b : Bool)
    (i : List (Token × Locs)) (r : List CmlPT) (l : Locs)
    (sfx : List (Token × Locs))
    (eo : Option (Locs × List HolChar)) (res : List HolChar) :
    (N ∈ ({.nPbase, .nPtuple, .nPattern, .nPapp, .nPatternList,
        .nPas, .nPcons, .nV} : Set Nonterminal) ∧ b = false ∧
      (i ≠ [] → (holHd i).1 ∈ stoppers N) ∧
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N) ∧
      PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo) →
      PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id) (.success (i ++ sfx) r eo)) ∧
    (N = .nPbase ∧ b = true ∧
      (i ≠ [] → (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) ∧
      (i = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) ∧
      PegEvalList cmlPEG (i0, .nt (mkNT N) id) (i, rlist, (l, res)) →
      ∃ res', PegEvalList cmlPEG (i0 ++ sfx, .nt (mkNT N) id)
        (i ++ sfx, rlist, res')) := by
  have key : ∀ (N : Nonterminal) (i0 : List (Token × Locs))
      (rlist : List (List CmlPT)) (b : Bool), PatternMonoAt N i0 b rlist := by
    intro N i0 rlist b
    let target : PatKey → Prop := fun k =>
      ∀ (N : Nonterminal) (i0 : List (Token × Locs))
        (rlist : List (List CmlPT)) (b : Bool),
        patKey N i0 b rlist = k → PatternMonoAt N i0 b rlist
    have htarget : ∀ k, target k := by
      intro k
      induction k using (patKeyLt_wf).induction with
      | h k ih =>
        intro N i0 rlist b hk
        have hbelow : PatternMonoBelow N i0 b rlist := by
          intro N' i0' b' rlist' hlt
          rw [hk] at hlt
          exact ih (patKey N' i0' b' rlist') hlt N' i0' rlist' b' rfl
        by_cases hb : b = false
        · subst b
          constructor
          · intro _ hmem
            simp only [PatternMonoSet, Set.mem_insert_iff,
              Set.mem_singleton_iff] at hmem
            rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact patternMono_nPbase i0 rlist hbelow (by simp [PatternMonoSet])
            · exact patternMono_nPtuple i0 rlist hbelow (by simp [PatternMonoSet])
            · exact patternMono_nPattern i0 rlist hbelow (by simp [PatternMonoSet])
            · exact patternMono_nPapp i0 rlist hbelow (by simp [PatternMonoSet])
            · exact patternMono_nPatternList i0 rlist hbelow
                (by simp [PatternMonoSet])
            · exact patternMono_nPas i0 rlist hbelow (by simp [PatternMonoSet])
            · exact patternMono_nPcons i0 rlist hbelow (by simp [PatternMonoSet])
            · exact patternMono_nV i0 rlist hbelow (by simp [PatternMonoSet])
          · intro hfalse
            cases hfalse
        · have hbtrue : b = true := by
            cases b
            all_goals simp_all
          subst b
          constructor
          · intro htrue
            cases htrue
          · intro _ hN
            subst N
            exact patternMono_list i0 rlist hbelow
    exact htarget (patKey N i0 b rlist) N i0 rlist b rfl
  have hAt := key N i0 rlist b
  constructor
  · intro hprem
    obtain ⟨hmem, hb, hst, hstx, hpe⟩ := hprem
    have hmem' : N ∈ PatternMonoSet := by simpa [PatternMonoSet] using hmem
    exact hAt.1 hb hmem' i r sfx eo hst hstx hpe
  · intro hprem
    obtain ⟨hN, hb, hst, hstx, hlist⟩ := hprem
    subst N
    exact hAt.2 hb rfl i l sfx res hst hstx hlist

end Flapjack.CakeParser
