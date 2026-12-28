module

public import Flapjack.CakeParser.PegComplete.PatternMonoCore
public import Flapjack.CakeParser.PegComplete.TypeMonotone

@[expose] public section

/-! Success and list cases of `Pattern_input_monotone0`
(`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`).  Rule shapes and
side-condition facts are shared with `PatternMonoCore`; the assembling
well-founded induction and the tagged declaration live below. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

private abbrev PT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs

private theorem stoppers_nPatternList_subset_nPattern :
    stoppers .nPatternList ⊆ stoppers .nPattern := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem stoppers_nPcons_subset_nPapp :
    stoppers .nPcons ⊆ stoppers .nPapp := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem stoppers_nPattern_subset_nPas :
    stoppers .nPattern ⊆ stoppers .nPas := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem comma_notin_stoppers_nPatternList :
    (.commaT : Token) ∉ stoppers .nPatternList := by
  simp [stoppers]

private theorem comma_mem_stoppers_nPattern :
    (.commaT : Token) ∈ stoppers .nPattern := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

private theorem colon_mem_stoppers_nPas :
    (.colonT : Token) ∈ stoppers .nPas := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

private theorem colon_notin_stoppers_nPattern :
    (.colonT : Token) ∉ stoppers .nPattern := by
  simp [stoppers]

private theorem symbol_cons_notin_stoppers_nPcons :
    (.symbolT (ofString "::") : Token) ∉ stoppers .nPcons := by
  simp [stoppers]

private theorem symbol_cons_mem_stoppers_nPapp :
    (.symbolT (ofString "::") : Token) ∈ stoppers .nPapp := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

private theorem rpar_mem_stoppers_nPatternList :
    (.rparT : Token) ∈ stoppers .nPatternList := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

private theorem rbrack_mem_stoppers_nPatternList :
    (.rbrackT : Token) ∈ stoppers .nPatternList := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

private theorem patternList_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPatternList)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nPatternList) (.failure fl fe) := by
  have hmem : (.nt (mkNT .nPatternList) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nPatternList) rest tk l
    ⟨h, notPeg0_nPatternList, hmem⟩

private theorem mem_stoppers_nPbase {tk : Token} : tk ∈ stoppers .nPbase := by
  simp [stoppers]

private theorem mem_stoppers_nPtuple {tk : Token} : tk ∈ stoppers .nPtuple := by
  simp [stoppers]

private theorem stoppers_nPattern_subset_nType :
    stoppers .nPattern ⊆ stoppers .nType := by
  intro tk ht
  simp [stoppers, firstSet_nTyOp] at ht ⊢
  tauto

private theorem stoppers_nPapp_eq :
    stoppers .nPapp = (firstSet cmlG [Symbol.nt (mkNT .nPbase)])ᶜ := by
  ext tk
  simp [stoppers, firstSet_nPbase, Set.mem_compl_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range]
  tauto

private theorem stoppers_nPas_subset_nPcons :
    stoppers .nPas ⊆ stoppers .nPcons := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

private theorem asT_notin_stoppers_nPas :
    (.asT : Token) ∉ stoppers .nPas := by
  simp [stoppers]

private theorem nV_length_succ
    (i0 i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, pnt .nV) (.success i r eo)) :
    i0.length = i.length + 1 := by
  have hrule := peg_nt_rule_eval cmlPEG_rules_nV_choice (by simpa [pnt] using h)
  rw [nVRule_unfold, peg_choicel_cons_success_iff] at hrule
  rcases hrule with htok | ⟨_, _, _, _, htail, _⟩
  · rw [peg_eval_tok_SOME] at htok
    obtain ⟨tk, l, _, hi0, _, _⟩ := htok
    rw [hi0]
    simp
  · rw [peg_choicel_cons_success_iff] at htail
    rcases htail with hpeg | ⟨_, _, _, _, hnil, _⟩
    · rw [peg_pegf_success_iff] at hpeg
      obtain ⟨r0, eo0, htok, _, _⟩ := hpeg
      simp only [tokSymP, peg_eval_tok_SOME] at htok
      obtain ⟨tk, l, _, hi0, _, _⟩ := htok
      rw [hi0]
      simp
    · simp [peg_choicel_nil_success_iff] at hnil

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
    have hHeadMono : PatternSuccClause Head i0 :=
      ih.succ (N' := Head) (i0' := i0) (patKeyLt_of_same_rank_lt hrank)
    have h1ext := hHeadMono hmemHead i1 rh sfx eo1
      (fun hne => hsub (hst1 hne)) (fun hh => hsub (hstx1 hh)) h1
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
    have hHeadMono : PatternSuccClause Head i0 :=
      ih.succ (N' := Head) (i0' := i0) (patKeyLt_of_same_rank_lt hrank)
    have h1ext := hHeadMono hmemHead ((sep, l) :: i2) rh sfx eo1
      hst_head (fun hh => by cases hh.1) h1
    have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT Head) id) i0
      ((sep, l) :: i2) rh eo1 hnotHead h1
    have hi2_lt : i2.length < i0.length := by
      simp only [List.length_cons] at hlt
      omega
    have hnt1ext := tailMono i2 i rt2 eo2 sfx hi2_lt
      (fun hne => hsubTail (hst hne))
      (fun hh => hsubTail (hstx hh)) hnt1
    refine ⟨((sep, l) :: i2) ++ sfx, rh, ⟨eo1, h1ext⟩, rt, ⟨none, ?_⟩,
      heo, hr⟩
    refine Or.inr ⟨i2 ++ sfx, l, ?_, rt2, ⟨eo2, hnt1ext⟩, rfl, hrt_eq⟩
    rw [List.cons_append]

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

private theorem nV_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nV) (.failure fl fe) := by
  have hmem : (.nt (mkNT .nV) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nV) rest tk l
    ⟨h, notPeg0_nV, hmem⟩

private theorem ctor_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nConstructorName)
      (.failure fl fe) := by
  have hmem : (.nt (mkNT .nConstructorName) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nConstructorName) rest tk l
    ⟨h, notPeg0_nConstructorName, hmem⟩

private theorem ptuple_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nPtuple) (.failure fl fe) := by
  have hmem : (.nt (mkNT .nPtuple) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nPtuple) rest tk l
    ⟨h, notPeg0_nPtuple, hmem⟩

private theorem tok_fail_pred {p : Token → Bool} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hP : p tk = false) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, .tok p mktokLf)
      (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, peg_tok_failure_of_false cmlPEG (f := mktokLf) hP⟩

private theorem tokeq_fail_ne {t tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, tokeq t) (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, pegEval_tokeq_failure_ne (G := cmlPEG) t hne⟩

private theorem seql_tok_fail_ne {t tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (tail : List CmlRule)
    (f : List CmlPT → List CmlPT) (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, seqlCml (tokeq t :: tail) f)
      (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, peg_seql_tok_fail_of_ne t tail f hne⟩

private theorem ctor_head_notin_nV {tk : Token}
    (h : tk ∈ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] := by
  rw [firstSet_nConstructorName []] at h
  intro hnv
  rw [firstSet_nV []] at hnv
  simp only [Set.mem_union, Set.mem_ofPred_eq] at h hnv
  rcases h with ⟨str, s, _, _, hup, rfl⟩ | ⟨s, _, hup, rfl⟩
  · rcases hnv with ⟨s', _, _, _, _, _, heq⟩ | ⟨s', heq, _⟩
    · simp at heq
    · simp at heq
  · rcases hnv with ⟨s', _, hlow, _, _, _, _, heq⟩ | ⟨s', heq, _⟩
    · cases heq
      rw [hup] at hlow
      simp at hlow
    · simp at heq

private theorem isInt_head_facts {tk : Token} (h : isInt tk = true) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] ∧
    isString tk = false ∧ isCharT tk = false ∧
    tk ≠ .underbarT ∧ tk ≠ .lbrackT ∧ tk ≠ .opT := by
  cases tk <;> simp [isInt, isString, isCharT, firstSet_nV,
    firstSet_nConstructorName, firstSet_nPtuple] at h ⊢

private theorem isString_head_facts {tk : Token} (h : isString tk = true) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] ∧
    isInt tk = false ∧ isCharT tk = false ∧
    tk ≠ .underbarT ∧ tk ≠ .lbrackT ∧ tk ≠ .opT := by
  cases tk <;> simp [isInt, isString, isCharT, firstSet_nV,
    firstSet_nConstructorName, firstSet_nPtuple] at h ⊢

private theorem isCharT_head_facts {tk : Token} (h : isCharT tk = true) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] ∧
    isInt tk = false ∧ isString tk = false ∧
    tk ≠ .underbarT ∧ tk ≠ .lbrackT ∧ tk ≠ .opT := by
  cases tk <;> simp [isInt, isString, isCharT, firstSet_nV,
    firstSet_nConstructorName, firstSet_nPtuple] at h ⊢

private theorem tok_list_success_append
    {p : Token → Bool} {f : Token × Locs → List CmlPT}
    {tk : Token} {l : Locs} {rest i : List (Token × Locs)}
    {r0 : List CmlPT} {eo : Option (Locs × List HolChar)}
    {sfx : List (Token × Locs)}
    (h : PegEval cmlPEG (((tk, l) :: rest), .tok p f) (.success i r0 eo)) :
    p tk = true ∧ i = rest ∧ r0 = f (tk, l) ∧
      PegEval cmlPEG (((tk, l) :: rest) ++ sfx, .tok p f)
        (.success (i ++ sfx) r0 none) := by
  rw [peg_eval_tok_SOME] at h
  obtain ⟨h0, l0, hP, hi0, hr0, heo0⟩ := h
  have hcons := (List.cons.injEq _ _ _ _).mp hi0
  obtain ⟨hpair, hrest⟩ := hcons
  obtain ⟨htk, hl⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpair
  have hP' : p tk = true := by simpa [← htk, ← hl] using hP
  have hr0' : r0 = f (tk, l) := by simpa [← htk, ← hl] using hr0
  refine ⟨hP', hrest.symm, hr0', ?_⟩
  have ht : PegEval cmlPEG ((tk, l) :: (rest ++ sfx), .tok p f)
      (.success (rest ++ sfx) (f (tk, l)) none) := by
    apply PegEval.tokSuccess
    exact hP'
  simpa [hrest.symm, hr0'] using ht

private theorem rbrack_notin_firstSet_nPatternList :
    (.rbrackT : Token) ∉ firstSet cmlG [Symbol.nt (mkNT .nPatternList)] := by
  simp [firstSet_nPatternList, firstSet_nPattern, firstSet_nPbase,
    firstSet_nV, firstSet_nConstructorName]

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
  · rw [nPappFirstAlt_unfold] at hfirst
    rw [pegEval_seqlCml_cons_some] at hfirst
    obtain ⟨i1, rh, rt, eo1, hctor, hrest, hr⟩ := hfirst
    rw [pegEval_seqlCml_single] at hrest
    obtain ⟨i2, rr, eo2', hrpt, hi2, hrt, heo⟩ := hrest
    rw [peg_rpt_success_iff] at hrpt
    obtain ⟨l, err, hlist, hrr, heo2'⟩ := hrpt
    have hrt' : rt = rr := by simpa using hrt
    have hstNotIn : i ≠ [] →
        (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      intro hne
      have hmem := hst hne
      rw [stoppers_nPapp_eq] at hmem
      simpa [Set.mem_compl_iff] using hmem
    have hst2 : i2 ≠ [] →
        (holHd i2).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      intro hne
      have hne' : i ≠ [] := by
        rw [hi2]
        exact hne
      have h := hstNotIn hne'
      rw [hi2] at h
      exact h
    have hstx2 : i2 = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := ⟨by rw [hi2]; exact hh.1, hh.2⟩
      have hmem := hstx hh'
      rw [stoppers_nPapp_eq] at hmem
      simpa [Set.mem_compl_iff] using hmem
    have hi1_lt : i1.length < i0.length := by
      have h := not_peg0_LENGTH_decreases cmlPEG
        (.nt (mkNT .nConstructorName) id) i0 i1 rh eo1
        notPeg0_nConstructorName (by simpa [pnt] using hctor)
      exact h
    have hmono : ∀ (j : List (Token × Locs)), j.length < i0.length →
        ∀ (k : List (Token × Locs)) (r' : List CmlPT)
          (eo' : Option (Locs × List HolChar)),
          PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r' eo') →
          PegEval cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
            (.success (k ++ sfx) r' eo') := by
      intro j hj k r' eo' hpe
      have hsucc := ih.succ (N' := .nPbase) (i0' := j)
        (patKeyLt_of_input_lt hj) (by simp [PatternMonoSet])
      exact hsucc k r' sfx eo' (fun _ => by simp [stoppers])
        (fun _ => by simp [stoppers]) hpe
    have hPres : ∀ (j k : List (Token × Locs)) (r' : List CmlPT)
        (eo' : Option (Locs × List HolChar)), j.length < i0.length →
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r' eo') →
        k.length < i0.length := by
      intro j k r' eo' hj hpe
      have hdec := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id)
        j k r' eo' notPeg0_nPbase hpe
      omega
    obtain ⟨err', hlistExt⟩ := pegEvalList_nPbase_append sfx
      (fun j => j.length < i0.length) hmono hPres i1 i2 l err hi1_lt
      hst2 hstx2 hlist
    have hlistExt' : PegEvalList cmlPEG (i1 ++ sfx, pnt .nPbase)
        (i ++ sfx, l, err') := by
      rw [hi2]
      simpa [pnt] using hlistExt
    have hrptExt : PegEval cmlPEG (i1 ++ sfx,
        .rpt (pnt .nPbase) List.flatten) (.success (i ++ sfx) rr (some err')) :=
      (peg_rpt_success_iff cmlPEG (i1 ++ sfx) (i ++ sfx)
        (pnt .nPbase) List.flatten rr (some err')).mpr
        ⟨l, err', hlistExt', hrr, rfl⟩
    have hrestExt : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [.rpt (pnt .nPbase) List.flatten] id)
        (.success (i ++ sfx) rr none) := by
      have h := peg_seql_single_success cmlPEG
        (.rpt (pnt .nPbase) List.flatten) id hrptExt
      simpa using h
    have hctorExt : PegEval cmlPEG (i0 ++ sfx, pnt .nConstructorName)
        (.success (i1 ++ sfx) rh eo1) := by
      simpa [pnt] using nConstructorName_input_monotone i0 i1 rh eo1 sfx hctor
    have hfirstExt : PegEval cmlPEG (i0 ++ sfx, nPappFirstAlt)
        (.success (i ++ sfx) r none) := by
      rw [nPappFirstAlt_unfold]
      rw [pegEval_seqlCml_cons_some]
      refine ⟨i1 ++ sfx, rh, rr, eo1, hctorExt, ?_, ?_⟩
      · simpa using hrestExt
      · rw [hr, hrt']
    apply peg_nt_of_rule cmlPEG_rules_nPapp
    rw [nPappRule_unfold, peg_choicel_cons_success_iff]
    refine Or.inl ?_
    rw [heo]
    exact hfirstExt
  · rw [peg_choicel_cons_success_iff] at htail
    rcases htail with hsecond | ⟨eo3, fl3, fe3, hfail3, hnilChoice, heo3⟩
    · rw [peg_pegf_success_iff] at hsecond
      obtain ⟨rp, eop, hnPbase, hr2, heo2⟩ := hsecond
      have hfirstFailExt : PegEval cmlPEG (i0 ++ sfx, nPappFirstAlt)
          (.failure fl1 fe1) := by
        rw [nPappFirstAlt_unfold] at hfail1
        rw [peg_seql_cons_failure_iff] at hfail1
        rcases hfail1 with hctorFail | ⟨i1, rh, eo1, hctor, hrestFail⟩
        · cases i0 with
          | nil =>
            have hlt := not_peg0_LENGTH_decreases cmlPEG
              (.nt (mkNT .nPbase) id) [] i rp eop notPeg0_nPbase
              (by simpa [pnt] using hnPbase)
            simp at hlt
          | cons hd rest =>
            obtain ⟨tk, l⟩ := hd
            have hctorFail' : PegEval cmlPEG ((tk, l) :: rest, pnt .nConstructorName)
                (.failure fl1 fe1) := by simpa [pnt] using hctorFail
            have hctorFailExt := nConstructorName_NONE_input_monotone tk l rest
              fl1 fe1 sfx (by simpa [pnt] using hctorFail')
            have hhead : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
                pnt .nConstructorName) (.failure fl1 fe1) := by
              simpa [List.cons_append, pnt] using hctorFailExt
            rw [nPappFirstAlt_unfold]
            rw [peg_seql_cons_failure_iff]
            exact Or.inl hhead
        · rw [peg_seql_single_failure_iff] at hrestFail
          rw [peg_rpt_failure_iff] at hrestFail
          exact False.elim hrestFail
      have hnPbaseExt : PegEval cmlPEG (i0 ++ sfx, pnt .nPbase)
          (.success (i ++ sfx) rp eop) := by
        have hsucc := ih.succ (N' := .nPbase) (i0' := i0)
          (patKeyLt_of_same_rank_lt (by pattern_side))
          (by simp [PatternMonoSet])
        exact hsucc i rp sfx eop (fun _ => by simp [stoppers])
          (fun _ => by simp [stoppers]) (by simpa [pnt] using hnPbase)
      have hsecondExt : PegEval cmlPEG (i0 ++ sfx,
          pegfCml (pnt .nPbase) (bindNT .nPapp))
          (.success (i ++ sfx) r none) := by
        rw [peg_pegf_success_iff]
        refine ⟨rp, eop, hnPbaseExt, ?_, rfl⟩
        exact hr2
      have htailChoiceExt : PegEval cmlPEG (i0 ++ sfx,
          choicelCml [pegfCml (pnt .nPbase) (bindNT .nPapp)])
          (.success (i ++ sfx) r eo2) := by
        rw [peg_choicel_cons_success_iff]
        refine Or.inl ?_
        rw [heo2]
        exact hsecondExt
      apply peg_nt_of_rule cmlPEG_rules_nPapp
      rw [nPappRule_unfold, peg_choicel_cons_success_iff]
      exact Or.inr ⟨eo2, fl1, fe1, hfirstFailExt, htailChoiceExt, heo_eq⟩
    · simp [peg_choicel_nil_success_iff] at hnilChoice

private theorem patternMono_nPas
    (i0 : List (Token × Locs)) (rlist : List (List CmlPT))
    (ih : PatternMonoBelow .nPas i0 false rlist) :
    PatternSuccClause .nPas i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hrule := peg_nt_rule_eval cmlPEG_rules_nPas h
  rw [nPasRule_unfold] at hrule
  rw [pegEval_seqlCml_cons_some] at hrule
  obtain ⟨i1, rtry, rpcons, eo1, htry, hrest, hr⟩ := hrule
  rw [pegEval_seqlCml_single] at hrest
  obtain ⟨i2, rc, eo2, hpcons, hi2, hrt, heo⟩ := hrest
  have hrt' : rpcons = rc := by simpa using hrt
  have hr' : r = bindNT .nPas (rtry ++ rc) := by
    rw [hr, hrt']
  have hstCons : i ≠ [] → (holHd i).1 ∈ stoppers .nPcons :=
    fun hne => stoppers_nPas_subset_nPcons (hst hne)
  have hstxCons : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons :=
    fun hh => stoppers_nPas_subset_nPcons (hstx hh)
  have hst2 : i2 ≠ [] → (holHd i2).1 ∈ stoppers .nPcons := by
    intro hne
    have hne' : i ≠ [] := by
      rw [hi2]
      exact hne
    have h := hstCons hne'
    rw [hi2] at h
    exact h
  have hstx2 : i2 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons := by
    intro hh
    exact hstxCons ⟨by rw [hi2]; exact hh.1, hh.2⟩
  rw [peg_try_success_iff] at htry
  rcases htry with ⟨flT, feT, hinnerFail, hi1, hrtry, heo1⟩ |
    ⟨iV, rV, eoV, hinnerSucc, hi1, hrtry, heo1⟩
  · rw [hi1] at hpcons
    have hinnerFailExt : ∃ fl' fe',
        PegEval cmlPEG (i0 ++ sfx, seqlCml [pnt .nV, tokeq .asT] id)
          (.failure fl' fe') := by
      rw [peg_seql_cons_failure_iff] at hinnerFail
      rcases hinnerFail with hnvFail | ⟨iF, rg, eoF, hnv, htailFail⟩
      · cases i0 with
        | nil =>
          have hlt := not_peg0_LENGTH_decreases cmlPEG
            (.nt (mkNT .nPcons) id) [] i2 rc eo2 notPeg0_nPcons
            (by simpa [pnt] using hpcons)
          simp at hlt
        | cons hd rest =>
          obtain ⟨tk, l⟩ := hd
          have hnvFail' : PegEval cmlPEG ((tk, l) :: rest, pnt .nV)
              (.failure flT feT) := by simpa [pnt] using hnvFail
          have hnvFailExt := nV_NONE_input_monotone tk l rest flT feT sfx
            (by simpa [pnt] using hnvFail')
          have hhead : PegEval cmlPEG (((tk, l) :: rest) ++ sfx, pnt .nV)
              (.failure flT feT) := by
            simpa [List.cons_append, pnt] using hnvFailExt
          refine ⟨flT, feT, ?_⟩
          rw [peg_seql_cons_failure_iff]
          exact Or.inl hhead
      · rw [peg_seql_single_failure_iff] at htailFail
        rw [pegEval_tokeq_failure] at htailFail
        have hnvExt : PegEval cmlPEG (i0 ++ sfx, pnt .nV)
            (.success (iF ++ sfx) rg eoF) := by
          simpa [pnt] using nV_input_monotone i0 iF rg eoF sfx
            (by simpa [pnt] using hnv)
        have htokFail : ∃ fl' fe', PegEval cmlPEG (iF ++ sfx, tokeq .asT)
            (.failure fl' fe') := by
          rcases htailFail with ⟨h, rest, hiF, hne, hfl, hfe⟩ |
            ⟨hiF, hfl, hfe⟩
          · refine ⟨h.2, cmlPEG.tokFalse, ?_⟩
            rw [hiF, List.cons_append]
            exact pegEval_tokeq_failure_ne (G := cmlPEG) .asT
              (tk := h.1) (l := h.2) (rest := rest ++ sfx) hne
          · have hi0_len : i0.length = 1 := by
              have h := nV_length_succ i0 iF rg eoF
                (by simpa [pnt] using hnv)
              rw [hiF] at h
              simpa using h
            have hi_empty : i = [] := by
              rw [hi2]
              have hdec := not_peg0_LENGTH_decreases cmlPEG
                (.nt (mkNT .nPcons) id) i0 i2 rc eo2 notPeg0_nPcons
                (by simpa [pnt] using hpcons)
              have : i2.length < 1 := by omega
              exact List.eq_nil_of_length_eq_zero (by omega)
            have hne_sfx : sfx ≠ [] → (holHd sfx).1 ≠ .asT := by
              intro hsfx heq
              have hmem := hstx ⟨hi_empty, hsfx⟩
              rw [heq] at hmem
              exact asT_notin_stoppers_nPas hmem
            cases sfx with
            | nil =>
              refine ⟨eof, cmlPEG.tokEof, ?_⟩
              rw [hiF]
              simpa using pegEval_tokeq_failure_nil (G := cmlPEG) .asT
            | cons hd tl =>
              obtain ⟨tk, l⟩ := hd
              have hne : tk ≠ .asT := by
                have h := hne_sfx (by simp)
                simpa [holHd] using h
              refine ⟨l, cmlPEG.tokFalse, ?_⟩
              rw [hiF]
              simpa using pegEval_tokeq_failure_ne (G := cmlPEG) .asT
                (tk := tk) (l := l) (rest := tl) hne
        obtain ⟨fl', fe', htokFail'⟩ := htokFail
        refine ⟨fl', fe', ?_⟩
        rw [peg_seql_cons_failure_iff]
        exact Or.inr ⟨iF ++ sfx, rg, eoF, hnvExt, by
          rw [peg_seql_single_failure_iff]
          exact htokFail'⟩
    obtain ⟨fl', fe', hinnerFailExt'⟩ := hinnerFailExt
    have htryExt : PegEval cmlPEG (i0 ++ sfx,
        tryCml (seqlCml [pnt .nV, tokeq .asT] id))
        (.success (i0 ++ sfx) [] (some (fl', fe'))) :=
      peg_try_success_of_fail cmlPEG
        (seqlCml [pnt .nV, tokeq .asT] id) hinnerFailExt'
    have hpconsExt : PegEval cmlPEG (i0 ++ sfx, pnt .nPcons)
        (.success (i ++ sfx) rc eo2) := by
      have hsuccP := ih.succ (N' := .nPcons) (i0' := i0)
        (patKeyLt_of_same_rank_lt (by pattern_side))
        (by simp [PatternMonoSet])
      have h := hsuccP i2 rc sfx eo2 hst2 hstx2
        (by simpa [pnt] using hpcons)
      simpa [hi2, pnt] using h
    have htail : PegEval cmlPEG (i0 ++ sfx, seqlCml [pnt .nPcons] id)
        (.success (i ++ sfx) rc none) := by
      have hs := peg_seql_single_success cmlPEG (pnt .nPcons) id hpconsExt
      simpa using hs
    have hr'' : r = bindNT .nPas ([] ++ rc) := by
      simpa [hrtry] using hr'
    apply peg_nt_of_rule cmlPEG_rules_nPas
    rw [nPasRule_unfold, pegEval_seqlCml_cons_some, heo]
    refine ⟨i0 ++ sfx, [], rc, some (fl', fe'), htryExt, htail, ?_⟩
    exact hr''
  · rw [pegEval_seqlCml_cons_some] at hinnerSucc
    obtain ⟨iV1, rnv, rtok, eoV1, hnv, htokrest, hrv⟩ := hinnerSucc
    rw [pegEval_seqlCml_single] at htokrest
    obtain ⟨iV2, ras, eoV2, hasT, hiV2, hrtok, heoV⟩ := htokrest
    rw [pegEval_tokeq_success] at hasT
    obtain ⟨las, restAs, hiV1, hiV2', hras, heoV2⟩ := hasT
    have hiV_eq : iV = restAs := by
      rw [hiV2, hiV2']
    have hnvExt : PegEval cmlPEG (i0 ++ sfx, pnt .nV)
        (.success (iV1 ++ sfx) rnv eoV1) := by
      simpa [pnt] using nV_input_monotone i0 iV1 rnv eoV1 sfx
        (by simpa [pnt] using hnv)
    have hasTExt : PegEval cmlPEG (iV1 ++ sfx, tokeq .asT)
        (.success (iV ++ sfx) ras none) := by
      rw [hiV1, List.cons_append, hiV2, hiV2']
      simpa [hras] using pegEval_tokeq_self cmlPEG .asT las (restAs ++ sfx)
    have htailInner : PegEval cmlPEG (iV1 ++ sfx, seqlCml [tokeq .asT] id)
        (.success (iV ++ sfx) ras none) := by
      have hs := peg_seql_single_success cmlPEG (tokeq .asT) id hasTExt
      simpa using hs
    have hrtok' : rtok = ras := by simpa using hrtok
    have hinnerSuccExt : PegEval cmlPEG (i0 ++ sfx,
        seqlCml [pnt .nV, tokeq .asT] id)
        (.success (iV ++ sfx) rV none) := by
      rw [hrv, hrtok']
      have hs := peg_seql_cons_success cmlPEG (pnt .nV) [tokeq .asT] id
        hnvExt htailInner
      simpa using hs
    have htryExt : PegEval cmlPEG (i0 ++ sfx,
        tryCml (seqlCml [pnt .nV, tokeq .asT] id))
        (.success (iV ++ sfx) rV none) :=
      peg_try_success_of_success cmlPEG
        (seqlCml [pnt .nV, tokeq .asT] id) hinnerSuccExt
    have hiV_lt : iV.length < i0.length := by
      have hdec := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nV) id)
        i0 iV1 rnv eoV1 notPeg0_nV (by simpa [pnt] using hnv)
      rw [hiV1] at hdec
      rw [hiV_eq]
      simp at hdec ⊢
      omega
    rw [hi1] at hpcons
    have hpconsExt : PegEval cmlPEG (iV ++ sfx, pnt .nPcons)
        (.success (i ++ sfx) rc eo2) := by
      have hsuccP := ih.succ (N' := .nPcons) (i0' := iV)
        (patKeyLt_of_input_lt hiV_lt) (by simp [PatternMonoSet])
      have h := hsuccP i2 rc sfx eo2 hst2 hstx2
        (by simpa [pnt] using hpcons)
      simpa [hi2, pnt] using h
    have htail : PegEval cmlPEG (iV ++ sfx, seqlCml [pnt .nPcons] id)
        (.success (i ++ sfx) rc none) := by
      have hs := peg_seql_single_success cmlPEG (pnt .nPcons) id hpconsExt
      simpa using hs
    have hr'' : r = bindNT .nPas (rV ++ rc) := by
      simpa [hrtry] using hr'
    apply peg_nt_of_rule cmlPEG_rules_nPas
    rw [nPasRule_unfold, pegEval_seqlCml_cons_some, heo]
    refine ⟨iV ++ sfx, rV, rc, none, htryExt, htail, ?_⟩
    exact hr''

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
        · exact nV_fail_of_notin hnotV
        · exact ctor_fail_of_notin hnotC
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
        · exact nV_fail_of_notin hnotV
        · exact ctor_fail_of_notin hnotC
        · exact tok_fail_pred (p := isInt) (tk := tk) (l := l)
            (rest := rest ++ sfx) hInt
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
        · exact nV_fail_of_notin hnotV
        · exact ctor_fail_of_notin hnotC
        · exact tok_fail_pred (p := isInt) (tk := tk) (l := l)
            (rest := rest ++ sfx) hInt
        · exact tok_fail_pred (p := isString) (tk := tk) (l := l)
            (rest := rest ++ sfx) hStr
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
        · exact nV_fail_of_notin (by simp [firstSet_nV])
        · exact ctor_fail_of_notin (by simp [firstSet_nConstructorName])
        · exact tok_fail_pred (p := isInt) (tk := .lparT) (l := l)
            (rest := rest ++ sfx) (by simp [isInt])
        · exact tok_fail_pred (p := isString) (tk := .lparT) (l := l)
            (rest := rest ++ sfx) (by simp [isString])
        · exact tok_fail_pred (p := isCharT) (tk := .lparT) (l := l)
            (rest := rest ++ sfx) (by simp [isCharT])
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
        · exact nV_fail_of_notin (by simp [firstSet_nV])
        · exact ctor_fail_of_notin (by simp [firstSet_nConstructorName])
        · exact tok_fail_pred (p := isInt) (tk := .underbarT) (l := l)
            (rest := rest ++ sfx) (by simp [isInt])
        · exact tok_fail_pred (p := isString) (tk := .underbarT) (l := l)
            (rest := rest ++ sfx) (by simp [isString])
        · exact tok_fail_pred (p := isCharT) (tk := .underbarT) (l := l)
            (rest := rest ++ sfx) (by simp [isCharT])
        · exact ptuple_fail_of_notin (by simp [firstSet_nPtuple])
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple]
        (tokeq .underbarT) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA8 | ⟨_, _, _, _, hchoice, _⟩
    · rw [pegEval_seqlCml_cons_some] at hA8
      obtain ⟨i1, rhB, rtB, eo1B, hlbrack, hBrest, hrB⟩ := hA8
      rw [pegEval_tokeq_success] at hlbrack
      obtain ⟨ll, restl, hilb, hilb_tail, hrlb, heolb⟩ := hlbrack
      have hconsB := (List.cons.injEq _ _ _ _).mp hilb
      obtain ⟨hpairB, hrestB⟩ := hconsB
      obtain ⟨htk_eq, hl_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpairB
      have hi1_rest : i1 = rest := hilb_tail.trans hrestB.symm
      have hrhB : rhB = mktokLf (.lbrackT, l) := by
        simpa [hl_eq] using hrlb
      rw [pegEval_seqlCml_cons_some] at hBrest
      obtain ⟨iTry, rhTry, rtTail, eoTry, htry, hrbTail, hrtB⟩ := hBrest
      rw [pegEval_seqlCml_single] at hrbTail
      obtain ⟨i2, rrB, eo2B, hrb, hi2', hrtTail, heoTail⟩ := hrbTail
      rw [pegEval_tokeq_success] at hrb
      obtain ⟨l1, rest1, hirb, hirb_tail, hrrB, heo_rb⟩ := hrb
      have hi_rest1 : i = rest1 := by rw [hi2', hirb_tail]
      have hrtTail' : rtTail = rrB := by simpa using hrtTail
      have hrtB' : rtB = rhTry ++ rrB := by
        rw [hrtB, hrtTail']; simp
      rw [peg_try_success_iff] at htry
      have hBrestExt : PegEval cmlPEG (i1 ++ sfx,
          seqlCml [tryCml (pnt .nPatternList), tokeq .rbrackT] id)
          (.success (i ++ sfx) rtB none) := by
        rcases htry with ⟨flT, feT, hpatFail, hiTry_eq, hrtry, heo_htry⟩ |
          ⟨iP, rP, eoP, hpat, hiTry_eq, hrtry, heo_htry⟩
        · have hi1_rb : i1 = (.rbrackT, l1) :: rest1 := by
            rw [← hiTry_eq]
            exact hirb
          have hfailExt := patternList_fail_of_notin (tk := .rbrackT)
            (l := l1) (rest := rest1 ++ sfx)
            rbrack_notin_firstSet_nPatternList
          obtain ⟨fl', fe', hfailExt'⟩ := hfailExt
          have hfailExt'' : PegEval cmlPEG (i1 ++ sfx, pnt .nPatternList)
              (.failure fl' fe') := by
            rw [hi1_rb]
            exact hfailExt'
          have htryExt : PegEval cmlPEG (i1 ++ sfx,
              tryCml (pnt .nPatternList))
              (.success (i1 ++ sfx) [] (some (fl', fe'))) :=
            peg_try_success_of_fail cmlPEG (pnt .nPatternList) hfailExt''
          have hrbExt : PegEval cmlPEG (i1 ++ sfx, tokeq .rbrackT)
              (.success (i ++ sfx) rrB none) := by
            rw [hi1_rb, hi_rest1]
            simpa [hrrB] using
              pegEval_tokeq_self cmlPEG .rbrackT l1 (rest1 ++ sfx)
          have htailExt : PegEval cmlPEG (i1 ++ sfx,
              seqlCml [tokeq .rbrackT] id)
              (.success (i ++ sfx) rrB none) := by
            have hs := peg_seql_single_success cmlPEG (tokeq .rbrackT) id hrbExt
            simpa using hs
          have hrtB_fail : rtB = rrB := by rw [hrtB', hrtry]; simp
          refine (pegEval_seqlCml_cons_some cmlPEG (i1 ++ sfx)
            (tryCml (pnt .nPatternList)) [tokeq .rbrackT] id
            (i ++ sfx) rtB none).mpr ?_
          refine ⟨i1 ++ sfx, [], rrB, some (fl', fe'), htryExt,
            htailExt, ?_⟩
          simp [hrtB_fail]
        · have hiP_rb : iP = (.rbrackT, l1) :: rest1 := by
            rw [← hiTry_eq]
            exact hirb
          have hi1_lt : i1.length < ((tk, l) :: rest).length := by
            rw [hi1_rest]
            simp
          have hstP : iP ≠ [] → (holHd iP).1 ∈ stoppers .nPatternList := by
            intro _
            rw [hiP_rb]
            simpa [holHd] using rbrack_mem_stoppers_nPatternList
          have hstxP : iP = [] ∧ sfx ≠ [] →
              (holHd sfx).1 ∈ stoppers .nPatternList := by
            intro hh
            rw [hiP_rb] at hh
            exact absurd hh.1 (by simp)
          have hpatExt := ih.succ (N' := .nPatternList) (i0' := i1)
            (patKeyLt_of_input_lt hi1_lt) (by simp [PatternMonoSet])
            iP rP sfx eoP hstP hstxP (by simpa [pnt] using hpat)
          have htryExt : PegEval cmlPEG (i1 ++ sfx,
              tryCml (pnt .nPatternList))
              (.success (iP ++ sfx) rP eoP) :=
            peg_try_success_of_success cmlPEG (pnt .nPatternList)
              (by simpa [pnt] using hpatExt)
          have hrbExt : PegEval cmlPEG (iP ++ sfx, tokeq .rbrackT)
              (.success (i ++ sfx) rrB none) := by
            rw [hiP_rb, hi_rest1]
            simpa [hrrB] using
              pegEval_tokeq_self cmlPEG .rbrackT l1 (rest1 ++ sfx)
          have htailExt : PegEval cmlPEG (iP ++ sfx,
              seqlCml [tokeq .rbrackT] id)
              (.success (i ++ sfx) rrB none) := by
            have hs := peg_seql_single_success cmlPEG (tokeq .rbrackT) id hrbExt
            simpa using hs
          refine (pegEval_seqlCml_cons_some cmlPEG (i1 ++ sfx)
            (tryCml (pnt .nPatternList)) [tokeq .rbrackT] id
            (i ++ sfx) rtB none).mpr ?_
          refine ⟨iP ++ sfx, rP, rrB, eoP, htryExt, htailExt, ?_⟩
          rw [hrtB']
          simp [hrtry]
      have hlbrackExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
          tokeq .lbrackT) (.success (i1 ++ sfx) rhB none) := by
        rw [htk_eq, hi1_rest]
        simpa [hrhB] using
          pegEval_tokeq_self cmlPEG .lbrackT l (rest ++ sfx)
      have haExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
          seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
            tokeq .rbrackT] id) (.success (i ++ sfx) r0 none) := by
        refine (pegEval_seqlCml_cons_some cmlPEG (((tk, l) :: rest) ++ sfx)
          (tokeq .lbrackT) [tryCml (pnt .nPatternList), tokeq .rbrackT] id
          (i ++ sfx) r0 none).mpr ?_
        exact ⟨i1 ++ sfx, rhB, rtB, none, hlbrackExt, hBrestExt, by
          simpa using hrB⟩
      subst tk
      have hpre : ∀ b ∈ ([pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT] : List CmlRule), ∃ fl fe,
          PegEval cmlPEG (((.lbrackT, l) :: rest) ++ sfx, b)
            (.failure fl fe) := by
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact nV_fail_of_notin (by simp [firstSet_nV])
        · exact ctor_fail_of_notin (by simp [firstSet_nConstructorName])
        · exact tok_fail_pred (p := isInt) (tk := .lbrackT) (l := l)
            (rest := rest ++ sfx) (by simp [isInt])
        · exact tok_fail_pred (p := isString) (tk := .lbrackT) (l := l)
            (rest := rest ++ sfx) (by simp [isString])
        · exact tok_fail_pred (p := isCharT) (tk := .lbrackT) (l := l)
            (rest := rest ++ sfx) (by simp [isCharT])
        · exact ptuple_fail_of_notin (by simp [firstSet_nPtuple])
        · exact tokeq_fail_ne (t := .underbarT) (tk := .lbrackT)
            (l := l) (rest := rest ++ sfx) (by simp)
      refine finish ?_
      refine peg_choicel_prefix_success cmlPEG
        [pnt .nV, pnt .nConstructorName, .tok isInt mktokLf,
          .tok isString mktokLf, .tok isCharT mktokLf, pnt .nPtuple,
          tokeq .underbarT]
        (seqlCml [tokeq .lbrackT, tryCml (pnt .nPatternList),
          tokeq .rbrackT] id) _ hpre haExt
    rw [peg_choicel_cons_success_iff] at hchoice
    rcases hchoice with hA9 | ⟨_, _, _, _, hnilChoice, _⟩
    · rw [pegEval_seqlCml_cons_some] at hA9
      obtain ⟨i1, rhO, rtO, eo1O, hop, hOtail, hrO⟩ := hA9
      rw [pegEval_tokeq_success] at hop
      obtain ⟨lo, resto, hiop, hiop_tail, hrop, heo_op⟩ := hop
      have hconsO := (List.cons.injEq _ _ _ _).mp hiop
      obtain ⟨hpairO, hrestO⟩ := hconsO
      obtain ⟨htk_eq, hl_eq⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpairO
      have hi1_rest : i1 = rest := hiop_tail.trans hrestO.symm
      rw [pegEval_seqlCml_single] at hOtail
      obtain ⟨iOp, rtP, eoP, hNoOp, hi2, hrtP, heoTail⟩ := hOtail
      have hrhO : rhO = mktokLf (.opT, l) := by
        simpa [hl_eq] using hrop
      have hnodExt : PegEval cmlPEG (i1 ++ sfx, pnt .nOpID)
          (.success (i ++ sfx) rtP eoP) := by
        rw [hi2]
        simpa [pnt] using nOpID_input_monotone i1 iOp rtP eoP sfx
          (by simpa [pnt] using hNoOp)
      have htailO : PegEval cmlPEG (i1 ++ sfx, seqlCml [pnt .nOpID] id)
          (.success (i ++ sfx) rtO none) := by
        have hs := peg_seql_single_success cmlPEG (pnt .nOpID) id hnodExt
        simpa [hrtP] using hs
      have hopExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx, tokeq .opT)
          (.success (i1 ++ sfx) rhO none) := by
        rw [htk_eq, hi1_rest]
        simpa [hrhO] using
          pegEval_tokeq_self cmlPEG .opT l (rest ++ sfx)
      have haExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
          seqlCml [tokeq .opT, pnt .nOpID] id)
          (.success (i ++ sfx) r0 none) := by
        refine (pegEval_seqlCml_cons_some cmlPEG (((tk, l) :: rest) ++ sfx)
          (tokeq .opT) [pnt .nOpID] id (i ++ sfx) r0 none).mpr ?_
        exact ⟨i1 ++ sfx, rhO, rtO, none, hopExt, htailO, by
          simpa using hrO⟩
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
        · exact nV_fail_of_notin (by simp [firstSet_nV])
        · exact ctor_fail_of_notin (by simp [firstSet_nConstructorName])
        · exact tok_fail_pred (p := isInt) (tk := .opT) (l := l)
            (rest := rest ++ sfx) (by simp [isInt])
        · exact tok_fail_pred (p := isString) (tk := .opT) (l := l)
            (rest := rest ++ sfx) (by simp [isString])
        · exact tok_fail_pred (p := isCharT) (tk := .opT) (l := l)
            (rest := rest ++ sfx) (by simp [isCharT])
        · exact ptuple_fail_of_notin (by simp [firstSet_nPtuple])
        · exact tokeq_fail_ne (t := .underbarT) (tk := .opT) (l := l)
            (rest := rest ++ sfx) (by simp)
        · exact seql_tok_fail_ne (t := .lbrackT) (tk := .opT) (l := l)
            (rest := rest ++ sfx) [tryCml (pnt .nPatternList), tokeq .rbrackT]
            id (by simp)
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
  · rw [pegEval_seqlCml_cons_some] at h1
    obtain ⟨i1, rh, rt, eo1, hlpar, hrest, hr⟩ := h1
    rw [pegEval_seqlCml_cons_some] at hrest
    obtain ⟨i2, rr, rt2, eo2', hrpar, hnil, hrt⟩ := hrest
    rw [pegEval_seqlCml_nil] at hnil
    obtain ⟨hi_final, hrt2, heo_none⟩ := hnil
    rw [pegEval_tokeq_success] at hlpar hrpar
    obtain ⟨l0, rest0, hi0, hi1, hrh, heo1⟩ := hlpar
    obtain ⟨l1, rest1, hi1r, hi2, hrr, heo2r⟩ := hrpar
    have hrest0 : rest0 = (.rparT, l1) :: rest1 := by
      rw [← hi1, hi1r]
    have hi : i = rest1 := by
      rw [hi_final, hi2]
    have hrt_eq : rt = rr := by
      rw [hrt, hrt2]
      simp
    have hr' : r = bindNT .nPtuple
        (mktokLf (.lparT, l0) ++ mktokLf (.rparT, l1)) := by
      rw [hr, hrt_eq, hrh, hrr]
    have hlparT : PegEval cmlPEG
        ((.lparT, l0) :: ((.rparT, l1) :: (rest1 ++ sfx)), tokeq .lparT)
        (.success ((.rparT, l1) :: (rest1 ++ sfx))
          (mktokLf (.lparT, l0)) none) :=
      pegEval_tokeq_self cmlPEG .lparT l0 ((.rparT, l1) :: (rest1 ++ sfx))
    have hrparT : PegEval cmlPEG ((.rparT, l1) :: (rest1 ++ sfx),
        tokeq .rparT) (.success (rest1 ++ sfx) (mktokLf (.rparT, l1)) none) :=
      pegEval_tokeq_self cmlPEG .rparT l1 (rest1 ++ sfx)
    have htailT : PegEval cmlPEG ((.rparT, l1) :: (rest1 ++ sfx),
        seqlCml [tokeq .rparT] id)
        (.success (rest1 ++ sfx) (mktokLf (.rparT, l1)) none) := by
      have hs := peg_seql_single_success cmlPEG (tokeq .rparT) id hrparT
      simpa using hs
    have halt1T : PegEval cmlPEG
        (((.lparT, l0) :: ((.rparT, l1) :: (rest1 ++ sfx))),
        seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nPtuple))
        (.success (rest1 ++ sfx)
          (bindNT .nPtuple
            (mktokLf (.lparT, l0) ++ mktokLf (.rparT, l1))) none) := by
      have hs := peg_seql_cons_success cmlPEG (tokeq .lparT) [tokeq .rparT]
        (bindNT .nPtuple) hlparT htailT
      simpa using hs
    have hgoal := peg_nt_of_rule cmlPEG_rules_nPtuple (n := .nPtuple)
      (i0 := ((.lparT, l0) :: ((.rparT, l1) :: (rest1 ++ sfx))))
      (i := rest1 ++ sfx)
      (r := bindNT .nPtuple
        (mktokLf (.lparT, l0) ++ mktokLf (.rparT, l1)))
      (eo := none)
      (by
        rw [nPtupleRule_unfold, peg_choicel_cons_success_iff]
        exact Or.inl halt1T)
    have hi0' : i0 ++ sfx =
        (.lparT, l0) :: ((.rparT, l1) :: (rest1 ++ sfx)) := by
      rw [hi0, hrest0]
      simp [List.cons_append]
    rw [hi, heo_none, hr']
    simpa [hi0'] using hgoal
  · rw [peg_choicel_cons_success_iff] at htail
    rcases htail with h2 | ⟨eo3, fl3, fe3, hfail3, hnilChoice, heo3⟩
    · rw [pegEval_seqlCml_cons_some] at h2
      obtain ⟨i1, rh, rt, eo3, hlpar, hrest, hr⟩ := h2
      rw [pegEval_seqlCml_cons_some] at hrest
      obtain ⟨i2, rp, rt2, eo4, hpat, hrest2, hrt⟩ := hrest
      rw [pegEval_seqlCml_single] at hrest2
      obtain ⟨i3, rr, eo5, hrpar, hi_i3, hrt2, heo2⟩ := hrest2
      have hlparOrig := hlpar
      rw [pegEval_tokeq_success] at hlpar hrpar
      obtain ⟨l0, rest0, hi0, hi1, hrh, heo1⟩ := hlpar
      obtain ⟨l1, rest1, hi2, hi3, hrr, heo5⟩ := hrpar
      have hrt2' : rt2 = rr := by
        simpa using hrt2
      have hrt' : rt = rp ++ rr := by
        simpa [hrt2'] using hrt
      have hi : i = rest1 := by
        rw [hi_i3, hi3]
      have hr' : r = bindNT .nPtuple
          (rh ++ (rp ++ mktokLf (.rparT, l1))) := by
        rw [hr, hrt', hrr]
      have heo2' : eo2 = none := heo2
      have heo_final : eo = some (fl1, fe1) := by
        rw [heo_eq, heo2']
        simp [optmax]
      have hpat_lt : i1.length < i0.length := by
        rw [hi0, hi1]
        simp
      have hst2 : i2 ≠ [] → (holHd i2).1 ∈ stoppers .nPatternList := by
        intro _
        rw [hi2]
        simpa [holHd] using rpar_mem_stoppers_nPatternList
      have hstx2 : i2 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPatternList := by
        intro hh
        rw [hi2] at hh
        exact absurd hh.1 (by simp)
      have hpatExt := ih.succ (N' := .nPatternList) (i0' := i1)
        (patKeyLt_of_input_lt hpat_lt) (by simp [PatternMonoSet])
        i2 rp sfx eo4 hst2 hstx2 hpat
      have hlparT : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
          (.success (i1 ++ sfx) (mktokLf (.lparT, l0)) none) := by
        rw [hi0, hi1, List.cons_append]
        exact pegEval_tokeq_self cmlPEG .lparT l0 (rest0 ++ sfx)
      have hpat_ext' : PegEval cmlPEG (i1 ++ sfx, pnt .nPatternList)
          (.success (i2 ++ sfx) rp eo4) := by
        simpa [pnt] using hpatExt
      have hrparT : PegEval cmlPEG (i2 ++ sfx, tokeq .rparT)
          (.success (i ++ sfx) (mktokLf (.rparT, l1)) none) := by
        rw [hi2, hi, List.cons_append]
        exact pegEval_tokeq_self cmlPEG .rparT l1 (rest1 ++ sfx)
      have htailR : PegEval cmlPEG (i2 ++ sfx, seqlCml [tokeq .rparT] id)
          (.success (i ++ sfx) (mktokLf (.rparT, l1)) none) := by
        have hs := peg_seql_single_success cmlPEG (tokeq .rparT) id hrparT
        simpa using hs
      have halt2Tail : PegEval cmlPEG (i1 ++ sfx,
          seqlCml [pnt .nPatternList, tokeq .rparT] id)
          (.success (i ++ sfx) (rp ++ mktokLf (.rparT, l1)) none) := by
        have hs := peg_seql_cons_success cmlPEG (pnt .nPatternList)
          [tokeq .rparT] id hpat_ext' htailR
        simpa using hs
      have halt2T : PegEval cmlPEG (i0 ++ sfx,
          seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT]
            (bindNT .nPtuple))
          (.success (i ++ sfx)
            (bindNT .nPtuple (rh ++ (rp ++ mktokLf (.rparT, l1)))) none) := by
        have hs := peg_seql_cons_success cmlPEG (tokeq .lparT)
          [pnt .nPatternList, tokeq .rparT] (bindNT .nPtuple) hlparT halt2Tail
        simpa [hrh] using hs
      have halt2Choice : PegEval cmlPEG (i0 ++ sfx, choicelCml
          [seqlCml [tokeq .lparT, tokeq .rparT] (bindNT .nPtuple),
           seqlCml [tokeq .lparT, pnt .nPatternList, tokeq .rparT]
             (bindNT .nPtuple)]) (.success (i ++ sfx)
          (bindNT .nPtuple (rh ++ (rp ++ mktokLf (.rparT, l1))))
          (some (fl1, fe1))) := by
        rw [peg_choicel_cons_success_iff]
        refine Or.inr ⟨none, fl1, fe1, ?_, ?_, ?_⟩
        · rw [peg_seql_cons_failure_iff]
          refine Or.inr ⟨i1 ++ sfx, rh, none, ?_, ?_⟩
          · rw [hi0, hi1, List.cons_append]
            simpa [hrh] using pegEval_tokeq_self cmlPEG .lparT l0 (rest0 ++ sfx)
          · rw [peg_seql_single_failure_iff]
            have hfail1' := hfail1
            rw [peg_seql_cons_failure_iff] at hfail1'
            rcases hfail1' with hlpFail | ⟨iF, rhF, eoF, hlpSucc, hrestFail⟩
            · have hs := peg_det_success cmlPEG hlparOrig hlpFail
              simp at hs
            · have hs := peg_det_success cmlPEG hlparOrig hlpSucc
              simp only [PegResult.success.injEq] at hs
              obtain ⟨hiF, hrhF, heoF⟩ := hs
              subst iF
              subst rhF
              subst eoF
              rw [peg_seql_single_failure_iff] at hrestFail
              rw [pegEval_tokeq_failure] at hrestFail
              rcases hrestFail with ⟨h, rest, hi1', hne, hfl, hfe⟩ |
                ⟨hi1nil, hfl, hfe⟩
              · subst fl1
                subst fe1
                rw [hi1', List.cons_append]
                exact pegEval_tokeq_failure_ne (G := cmlPEG) .rparT (tk := h.1)
                  (l := h.2) (rest := rest ++ sfx) hne
              · have hlt := not_peg0_LENGTH_decreases cmlPEG
                  (.nt (mkNT .nPatternList) id) i1 i2 rp eo4
                  notPeg0_nPatternList hpat
                simp [hi1nil] at hlt
        · rw [peg_choicel_cons_success_iff]
          exact Or.inl halt2T
        · simp [optmax]
      have hgoal := peg_nt_of_rule cmlPEG_rules_nPtuple (n := .nPtuple)
        (i0 := i0 ++ sfx) (i := i ++ sfx)
        (r := bindNT .nPtuple (rh ++ (rp ++ mktokLf (.rparT, l1))))
        (eo := some (fl1, fe1))
        (by
          rw [nPtupleRule_unfold]
          exact halt2Choice)
      rw [hr', heo_final]
      exact hgoal
    · simp [peg_choicel_nil_success_iff] at hnilChoice

/-- Original `Pattern_input_monotone0` (`pegCompleteScript.sml:1363`,
    source-local): the well-founded induction assembling the eight pattern
    nonterminal success/list cases.

    Length note: HOL proves this in 281 lines. `PatternMonoCore` plus this file
    are about 1,640 lines (about 5.8x): the ordered-choice nonterminal cases
    spell out prefix failures and first-token discrimination that HOL's
    `simp`/`gvs` discharge. A compositional shortening is tracked next. -/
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
        · have hbtrue : b = true := by cases b <;> simp_all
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
