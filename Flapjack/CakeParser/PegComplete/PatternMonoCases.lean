module

public import Flapjack.CakeParser.PegExt

@[expose] public section

/-! Pattern-nonterminal success and failure helpers for
`Pattern_input_monotone0` (`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`). -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

theorem nV_length_succ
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

theorem nV_asT_seql_succ_result
    (i0 sfx : List (Token × Locs)) (i : List (Token × Locs))
    (r : List CmlPT) (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, seqlCml [pnt .nV, tokeq .asT] id)
      (.success i r eo)) :
    ∃ eo', PegEval cmlPEG (i0 ++ sfx,
      seqlCml [pnt .nV, tokeq .asT] id) (.success (i ++ sfx) r eo') := by
  have hhead : PegSuccResultExt cmlPEG i0 sfx (fun _ => True) (pnt .nV) :=
    pegSuccResultExt_of_pointwise (fun i r eo hpe => by
      simpa [pnt] using nV_input_monotone i0 i r eo sfx
        (by simpa [pnt] using hpe))
  have htail : ∀ i1 r1 eo1, PegEval cmlPEG (i0, pnt .nV) (.success i1 r1 eo1) →
      PegSuccResultExt cmlPEG i1 sfx (fun _ => True)
        (seqlCml [tokeq .asT] id) := by
    intro i1 _ _ _
    exact pegSuccResultExt_seql_single (P := fun _ => True)
      (pegSuccResultExt_tokeq cmlPEG)
  have hres := pegSuccResultExt_seql_cons (G := cmlPEG) (i0 := i0) (sfx := sfx)
    (P := fun _ => True) (Q := fun _ => True) (h := pnt .nV)
    (t := [tokeq .asT]) (f := id) hhead (fun _ _ _ _ => trivial) htail
  exact hres i r eo trivial h

theorem nV_asT_seql_success_length_lt
    {i0 i : List (Token × Locs)} {r : List CmlPT}
    {eo : Option (Locs × List HolChar)}
    (h : PegEval cmlPEG (i0, seqlCml [pnt .nV, tokeq .asT] id)
      (.success i r eo)) :
    i.length < i0.length := by
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, hnv, htail, _⟩ := h
  rw [pegEval_seqlCml_single] at htail
  obtain ⟨i2, ras, eo2, hasT, hi2, _, _⟩ := htail
  rw [pegEval_tokeq_success] at hasT
  obtain ⟨_, rest, hi1, hi2', _, _⟩ := hasT
  have hlen := nV_length_succ i0 i1 rh eo1 (by simpa [pnt] using hnv)
  rw [hi1] at hlen
  rw [hi2, hi2']
  simp only [List.length_cons] at hlen ⊢
  omega

theorem nV_asT_seql_fail_head_append {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} {fl : Locs} {fe : List HolChar}
    {sfx : List (Token × Locs)}
    (h : PegEval cmlPEG ((tk, l) :: rest, pnt .nV) (.failure fl fe)) :
    ∃ fl' fe', PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
      seqlCml [pnt .nV, tokeq .asT] id) (.failure fl' fe') := by
  have h' := nV_NONE_input_monotone tk l rest fl fe sfx
    (by simpa [pnt] using h)
  refine ⟨fl, fe, ?_⟩
  rw [peg_seql_cons_failure_iff]
  refine Or.inl ?_
  simpa [List.cons_append, pnt] using h'

theorem nV_asT_seql_fail_tail_cons_append {i0 iF : List (Token × Locs)}
    {rg : List CmlPT} {eoF : Option (Locs × List HolChar)}
    {tk : Token} {l : Locs} {rest sfx : List (Token × Locs)}
    (hnv : PegEval cmlPEG (i0, pnt .nV) (.success iF rg eoF))
    (hiF : iF = (tk, l) :: rest) (hne : tk ≠ .asT) :
    ∃ fl' fe', PegEval cmlPEG (i0 ++ sfx,
      seqlCml [pnt .nV, tokeq .asT] id) (.failure fl' fe') := by
  have hnvExt : PegEval cmlPEG (i0 ++ sfx, pnt .nV)
      (.success (iF ++ sfx) rg eoF) := by
    simpa [pnt] using nV_input_monotone i0 iF rg eoF sfx
      (by simpa [pnt] using hnv)
  have htokExt : PegEval cmlPEG (iF ++ sfx, tokeq .asT)
      (.failure l cmlPEG.tokFalse) := by
    rw [hiF, List.cons_append]
    exact pegEval_tokeq_failure_ne (G := cmlPEG) .asT (tk := tk) (l := l)
      (rest := rest ++ sfx) hne
  refine ⟨l, cmlPEG.tokFalse, ?_⟩
  exact peg_seql_cons_failure_of_tail cmlPEG (pnt .nV) [tokeq .asT] id
    hnvExt (peg_seql_single_failure cmlPEG (tokeq .asT) id htokExt)

theorem nV_asT_seql_fail_tail_nil_append {i0 iF : List (Token × Locs)}
    {rg : List CmlPT} {eoF : Option (Locs × List HolChar)}
    {sfx : List (Token × Locs)}
    (hnv : PegEval cmlPEG (i0, pnt .nV) (.success iF rg eoF))
    (hiF : iF = [])
    (hne : ∀ (tk : Token) (l : Locs) (rest : List (Token × Locs)),
      sfx = (tk, l) :: rest → tk ≠ .asT) :
    ∃ fl' fe', PegEval cmlPEG (i0 ++ sfx,
      seqlCml [pnt .nV, tokeq .asT] id) (.failure fl' fe') := by
  have hnvExt : PegEval cmlPEG (i0 ++ sfx, pnt .nV)
      (.success (iF ++ sfx) rg eoF) := by
    simpa [pnt] using nV_input_monotone i0 iF rg eoF sfx
      (by simpa [pnt] using hnv)
  have htok : ∃ fl fe, PegEval cmlPEG (sfx, tokeq .asT) (.failure fl fe) := by
    cases sfx with
    | nil => exact ⟨eof, cmlPEG.tokEof, pegEval_tokeq_failure_nil cmlPEG .asT⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      refine ⟨l, cmlPEG.tokFalse, ?_⟩
      exact pegEval_tokeq_failure_ne (G := cmlPEG) .asT (tk := tk) (l := l)
        (rest := tl) (hne tk l tl rfl)
  obtain ⟨fl', fe', htok'⟩ := htok
  have hiFsfx : iF ++ sfx = sfx := by
    rw [hiF]
    simp
  have htok'' : PegEval cmlPEG (iF ++ sfx, tokeq .asT) (.failure fl' fe') := by
    rw [hiFsfx]
    exact htok'
  refine ⟨fl', fe', ?_⟩
  exact peg_seql_cons_failure_of_tail cmlPEG (pnt .nV) [tokeq .asT] id
    hnvExt (peg_seql_single_failure cmlPEG (tokeq .asT) id htok'')

theorem ptupleAlt1_fail_append {i0 sfx : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar} {i : List (Token × Locs)}
    {r : List CmlPT} {eo : Option (Locs × List HolChar)}
    (hfail : PegEval cmlPEG (i0, seqlCml [tokeq .lparT, tokeq .rparT]
      (bindNT .nPtuple)) (.failure fl fe))
    (h2 : PegEval cmlPEG (i0, seqlCml [tokeq .lparT, pnt .nPatternList,
      tokeq .rparT] (bindNT .nPtuple)) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, seqlCml [tokeq .lparT, tokeq .rparT]
      (bindNT .nPtuple)) (.failure fl fe) := by
  rw [pegEval_seqlCml_cons_some] at h2
  obtain ⟨i1, rh, rt, eo3, hlpar, hrest, _⟩ := h2
  rw [pegEval_seqlCml_cons_some] at hrest
  obtain ⟨i2, rp, rt2, eo4, hpat, _, _⟩ := hrest
  rw [peg_seql_cons_failure_iff] at hfail
  rcases hfail with hlfail | ⟨i1', rh', eo1', hlpar', hrestFail⟩
  · have hs := peg_det_success cmlPEG hlpar hlfail
    simp at hs
  · have hs := peg_det_success cmlPEG hlpar hlpar'
    simp only [PegResult.success.injEq] at hs
    obtain ⟨hi1', _, _⟩ := hs
    rw [hi1'] at hrestFail
    rw [peg_seql_single_failure_iff] at hrestFail
    cases i1 with
    | nil =>
      have hlt := not_peg0_LENGTH_decreases cmlPEG
        (.nt (mkNT .nPatternList) id) [] i2 rp eo4 notPeg0_nPatternList
        (by simpa [pnt] using hpat)
      simp at hlt
    | cons hd rest =>
      obtain ⟨tk, l⟩ := hd
      have hrestExt : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
          tokeq .rparT) (.failure fl fe) :=
        tokeq_failure_cons_extend cmlPEG hrestFail
      have hheadExt : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
          (.success (((tk, l) :: rest) ++ sfx) rh eo3) :=
        (pegSuccExt_tokeq (G := cmlPEG) (P := fun _ => True)
          (i0 := i0) (sfx := sfx) (t := .lparT))
          ((tk, l) :: rest) rh eo3 trivial hlpar
      exact peg_seql_cons_failure_of_tail cmlPEG (tokeq .lparT)
        [tokeq .rparT] (bindNT .nPtuple) hheadExt
        (peg_seql_single_failure cmlPEG (tokeq .rparT) id hrestExt)

theorem nV_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nV) (.failure fl fe) := by
  have hmem : (.nt (mkNT .nV) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nV) rest tk l
    ⟨h, notPeg0_nV, hmem⟩

theorem ctor_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nConstructorName)
      (.failure fl fe) := by
  have hmem : (.nt (mkNT .nConstructorName) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nConstructorName) rest tk l
    ⟨h, notPeg0_nConstructorName, hmem⟩

theorem ptuple_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nPtuple) (.failure fl fe) := by
  have hmem : (.nt (mkNT .nPtuple) id) ∈ Gexprs cmlPEG := by ntsMem
  simpa [pnt] using peg_respects_firstSets (mkNT .nPtuple) rest tk l
    ⟨h, notPeg0_nPtuple, hmem⟩

theorem ctor_head_notin_nV {tk : Token}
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

theorem isInt_head_facts {tk : Token} (h : isInt tk = true) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] ∧
    isString tk = false ∧ isCharT tk = false ∧
    tk ≠ .underbarT ∧ tk ≠ .lbrackT ∧ tk ≠ .opT := by
  cases tk
  all_goals simp [isInt, isString, isCharT, firstSet_nV,
    firstSet_nConstructorName, firstSet_nPtuple] at h ⊢

theorem isString_head_facts {tk : Token} (h : isString tk = true) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] ∧
    isInt tk = false ∧ isCharT tk = false ∧
    tk ≠ .underbarT ∧ tk ≠ .lbrackT ∧ tk ≠ .opT := by
  cases tk
  all_goals simp [isInt, isString, isCharT, firstSet_nV,
    firstSet_nConstructorName, firstSet_nPtuple] at h ⊢

theorem isCharT_head_facts {tk : Token} (h : isCharT tk = true) :
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nV)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nConstructorName)] ∧
    tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPtuple)] ∧
    isInt tk = false ∧ isString tk = false ∧
    tk ≠ .underbarT ∧ tk ≠ .lbrackT ∧ tk ≠ .opT := by
  cases tk
  all_goals simp [isInt, isString, isCharT, firstSet_nV,
    firstSet_nConstructorName, firstSet_nPtuple] at h ⊢

theorem rbrack_notin_firstSet_nPatternList :
    (.rbrackT : Token) ∉ firstSet cmlG [Symbol.nt (mkNT .nPatternList)] := by
  simp [firstSet_nPatternList, firstSet_nPattern, firstSet_nPbase,
    firstSet_nV, firstSet_nConstructorName]

theorem nPbase_failure_append
    (k sfx : List (Token × Locs)) (fl : Locs) (fe : List HolChar)
    (hfail : PegEval cmlPEG (k, .nt (mkNT .nPbase) id) (.failure fl fe))
    (hst : k ≠ [] → (holHd k).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hstx : k = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) :
    ∃ fl' fe', PegEval cmlPEG (k ++ sfx, .nt (mkNT .nPbase) id)
      (.failure fl' fe') := by
  cases k with
  | nil =>
    cases sfx with
    | nil => exact ⟨fl, fe, by simpa using hfail⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
        simpa [holHd] using hstx ⟨rfl, by simp⟩
      have hmem : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
      exact peg_respects_firstSets (mkNT .nPbase) tl tk l
        ⟨hnot, notPeg0_nPbase, hmem⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      simpa [holHd] using hst (by simp)
    have hmem : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
    exact peg_respects_firstSets (mkNT .nPbase) (tl ++ sfx) tk l
      ⟨hnot, notPeg0_nPbase, hmem⟩

theorem pegEvalList_nPbase_append
    (sfx : List (Token × Locs))
    (P : List (Token × Locs) → Prop)
    (hmono : ∀ (j : List (Token × Locs)), P j →
      ∀ (k : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r eo) →
        PegEval cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
          (.success (k ++ sfx) r eo))
    (hPres : ∀ (j k : List (Token × Locs)) (r : List CmlPT)
      (eo : Option (Locs × List HolChar)), P j →
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r eo) → P k)
    (j k : List (Token × Locs)) (pts : List (List CmlPT))
    (err : Locs × List HolChar)
    (hPj : P j)
    (hst : k ≠ [] → (holHd k).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hstx : k = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hlist : PegEvalList cmlPEG (j, .nt (mkNT .nPbase) id) (k, pts, err)) :
    ∃ err', PegEvalList cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
      (k ++ sfx, pts, err') := by
  revert j k err hPj hst hstx hlist
  induction pts with
  | nil =>
    intro j k err hPj hst hstx hlist
    cases hlist with
    | listNil e s fl fe hfail =>
      obtain ⟨fl', fe', hfail'⟩ :=
        nPbase_failure_append j sfx fl fe hfail hst hstx
      exact ⟨(fl', fe'), PegEvalList.listNil _ (j ++ sfx) fl' fe' hfail'⟩
  | cons pt pts ih =>
    intro j k err hPj hst hstx hlist
    cases hlist with
    | listCons e eo0 eo s0 s1 s2 c cs hstep hrest =>
      have hP1 : P s1 := hPres j s1 pt eo0 hPj hstep
      have hstep_ext := hmono j hPj s1 pt eo0 hstep
      obtain ⟨err', hrest_ext⟩ := ih s1 k err hP1 hst hstx hrest
      exact ⟨err', PegEvalList.listCons _ eo0 err' (j ++ sfx) (s1 ++ sfx)
        (k ++ sfx) pt pts hstep_ext hrest_ext⟩

theorem nPappFirstAlt_succ_result
    (i0 sfx i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (hstNotIn : i ≠ [] →
      (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hstxNotIn : i = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)])
    (hmono : ∀ (j : List (Token × Locs)), j.length < i0.length →
      ∀ (k : List (Token × Locs)) (r' : List CmlPT)
        (eo' : Option (Locs × List HolChar)),
        PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r' eo') →
        PegEval cmlPEG (j ++ sfx, .nt (mkNT .nPbase) id)
          (.success (k ++ sfx) r' eo'))
    (hpres : ∀ (j k : List (Token × Locs)) (r' : List CmlPT)
      (eo' : Option (Locs × List HolChar)), j.length < i0.length →
      PegEval cmlPEG (j, .nt (mkNT .nPbase) id) (.success k r' eo') →
      k.length < i0.length)
    (h : PegEval cmlPEG (i0, nPappFirstAlt) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, nPappFirstAlt) (.success (i ++ sfx) r eo) := by
  have heo : eo = none := pegEval_seqlCml_success_error_none h
  rw [nPappFirstAlt_unfold] at h
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, hctor, hrest, hr⟩ := h
  rw [pegEval_seqlCml_single] at hrest
  obtain ⟨i2, rr, eo2', hrpt, hi2, hrt, _⟩ := hrest
  rw [peg_rpt_success_iff] at hrpt
  obtain ⟨l, err, hlist, hrr, _⟩ := hrpt
  have hst2 : i2 ≠ [] →
      (holHd i2).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
    intro hne
    have hne' : i ≠ [] := by
      rw [hi2]
      exact hne
    have hmem := hstNotIn hne'
    rwa [hi2] at hmem
  have hstx2 : i2 = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
    intro hh
    exact hstxNotIn ⟨(by
      rw [hi2]
      exact hh.1), hh.2⟩
  have hi1_lt : i1.length < i0.length :=
    not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nConstructorName) id)
      i0 i1 rh eo1 notPeg0_nConstructorName (by simpa [pnt] using hctor)
  obtain ⟨err', hlistExt⟩ := pegEvalList_nPbase_append sfx
    (fun j => j.length < i0.length) hmono hpres i1 i2 l err hi1_lt
    hst2 hstx2 hlist
  have hlistExt' : PegEvalList cmlPEG (i1 ++ sfx, pnt .nPbase)
      (i ++ sfx, l, err') := by
    rw [hi2]
    exact hlistExt
  have hrptExt : PegEval cmlPEG (i1 ++ sfx,
      .rpt (pnt .nPbase) List.flatten)
      (.success (i ++ sfx) rr (some err')) :=
    (peg_rpt_success_iff cmlPEG (i1 ++ sfx) (i ++ sfx)
      (pnt .nPbase) List.flatten rr (some err')).mpr
      ⟨l, err', hlistExt', hrr, rfl⟩
  have hrestExt : PegEval cmlPEG (i1 ++ sfx,
      seqlCml [.rpt (pnt .nPbase) List.flatten] id)
      (.success (i ++ sfx) rr none) :=
    peg_seql_single_success cmlPEG (.rpt (pnt .nPbase) List.flatten)
      id hrptExt
  have hctorExt : PegEval cmlPEG (i0 ++ sfx, pnt .nConstructorName)
      (.success (i1 ++ sfx) rh eo1) := by
    simpa [pnt] using nConstructorName_input_monotone i0 i1 rh eo1 sfx hctor
  have hfin : PegEval cmlPEG (i0 ++ sfx, nPappFirstAlt)
      (.success (i ++ sfx) r none) := by
    rw [nPappFirstAlt_unfold, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rr, eo1, hctorExt, hrestExt, ?_⟩
    simp [hr, hrt]
  simpa [heo] using hfin

theorem nPappFirstAlt_fail_append {i0 sfx : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar} {rp : List (Token × Locs)}
    {r0 : List CmlPT} {eop : Option (Locs × List HolChar)}
    (hfail : PegEval cmlPEG (i0, nPappFirstAlt) (.failure fl fe))
    (hnPbase : PegEval cmlPEG (i0, pnt .nPbase) (.success rp r0 eop)) :
    PegEval cmlPEG (i0 ++ sfx, nPappFirstAlt) (.failure fl fe) := by
  rw [nPappFirstAlt_unfold] at hfail
  rw [peg_seql_cons_failure_iff] at hfail
  rcases hfail with hctorFail | ⟨i1, rh, eo1, hctor, hrestFail⟩
  · cases i0 with
    | nil =>
      have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPbase) id)
        [] rp r0 eop notPeg0_nPbase (by simpa [pnt] using hnPbase)
      simp at hlt
    | cons hd rest =>
      obtain ⟨tk, l⟩ := hd
      have hctorFail' : PegEval cmlPEG ((tk, l) :: rest, pnt .nConstructorName)
          (.failure fl fe) := by simpa [pnt] using hctorFail
      have hctorFailExt := nConstructorName_NONE_input_monotone tk l rest
        fl fe sfx (by simpa [pnt] using hctorFail')
      have hhead : PegEval cmlPEG (((tk, l) :: rest) ++ sfx,
          pnt .nConstructorName) (.failure fl fe) := by
        simpa [List.cons_append, pnt] using hctorFailExt
      rw [nPappFirstAlt_unfold, peg_seql_cons_failure_iff]
      exact Or.inl hhead
  · rw [peg_seql_single_failure_iff] at hrestFail
    rw [peg_rpt_failure_iff] at hrestFail
    exact False.elim hrestFail

macro "pattern_alt_fail" "(" tok:term ")" "(" l:term ")" "(" rest:term ")" :
    tactic => `(tactic| (
  first
  | (exact nV_fail_of_notin (tk := $tok) (l := $l) (rest := $rest)
      (by
        first
        | assumption
        | (simp only [firstSet_nV, Set.mem_union, Set.mem_ofPred_eq,
              reduceCtorEq, and_false, false_and, exists_false, or_false,
              false_or, not_false_eq_true]
           done)))
  | (exact ctor_fail_of_notin (tk := $tok) (l := $l) (rest := $rest)
      (by
        first
        | assumption
        | (simp only [firstSet_nConstructorName, Set.mem_union,
              Set.mem_ofPred_eq, reduceCtorEq, and_false, false_and,
              exists_false, or_false, false_or, not_false_eq_true]
           done)))
  | (exact tok_fail_pred (p := isInt) (tk := $tok) (l := $l) (rest := $rest)
      (by
        first
        | assumption
        | decide))
  | (exact tok_fail_pred (p := isString) (tk := $tok) (l := $l)
      (rest := $rest)
      (by
        first
        | assumption
        | decide))
  | (exact tok_fail_pred (p := isCharT) (tk := $tok) (l := $l)
      (rest := $rest)
      (by
        first
        | assumption
        | decide))
  | (exact ptuple_fail_of_notin (tk := $tok) (l := $l) (rest := $rest)
      (by
        first
        | assumption
        | (simp only [firstSet_nPtuple, Set.mem_singleton_iff, reduceCtorEq,
              and_false, false_and, exists_false, or_false, false_or,
              not_false_eq_true]
           done)))
  | (exact tokeq_fail_ne (t := .underbarT) (tk := $tok) (l := $l)
      (rest := $rest)
      (by
        first
        | assumption
        | decide))
  | (exact tokeq_fail_ne (t := .lbrackT) (tk := $tok) (l := $l)
      (rest := $rest)
      (by
        first
        | assumption
        | decide))
  | (exact seql_tok_fail_ne (t := .lbrackT) (tk := $tok) (l := $l)
      (rest := $rest) [tryCml (pnt .nPatternList), tokeq .rbrackT]
      id
      (by
        first
        | assumption
        | decide))))

theorem stoppers_nPatternList_subset_nPattern :
    stoppers .nPatternList ⊆ stoppers .nPattern := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

theorem stoppers_nPcons_subset_nPapp :
    stoppers .nPcons ⊆ stoppers .nPapp := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

theorem stoppers_nPattern_subset_nPas :
    stoppers .nPattern ⊆ stoppers .nPas := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

theorem comma_notin_stoppers_nPatternList :
    (.commaT : Token) ∉ stoppers .nPatternList := by
  simp [stoppers]

theorem comma_mem_stoppers_nPattern :
    (.commaT : Token) ∈ stoppers .nPattern := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

theorem colon_mem_stoppers_nPas :
    (.colonT : Token) ∈ stoppers .nPas := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

theorem colon_notin_stoppers_nPattern :
    (.colonT : Token) ∉ stoppers .nPattern := by
  simp [stoppers]

theorem symbol_cons_notin_stoppers_nPcons :
    (.symbolT (ofString "::") : Token) ∉ stoppers .nPcons := by
  simp [stoppers]

theorem symbol_cons_mem_stoppers_nPapp :
    (.symbolT (ofString "::") : Token) ∈ stoppers .nPapp := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

theorem rpar_mem_stoppers_nPatternList :
    (.rparT : Token) ∈ stoppers .nPatternList := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

theorem rbrack_mem_stoppers_nPatternList :
    (.rbrackT : Token) ∈ stoppers .nPatternList := by
  simp [stoppers, firstSet_nV, firstSet_nConstructorName, Grammar.validPrefixSym]

theorem mem_Gexprs_nPatternList :
    (.nt (mkNT .nPatternList) id) ∈ Gexprs cmlPEG := by
  ntsMem

theorem mem_stoppers_nPbase {tk : Token} : tk ∈ stoppers .nPbase := by
  simp [stoppers]

theorem stoppers_nPattern_subset_nType :
    stoppers .nPattern ⊆ stoppers .nType := by
  intro tk ht
  simp [stoppers, firstSet_nTyOp] at ht ⊢
  tauto

theorem stoppers_nPapp_eq :
    stoppers .nPapp = (firstSet cmlG [Symbol.nt (mkNT .nPbase)])ᶜ := by
  ext tk
  simp [stoppers, firstSet_nPbase, Set.mem_compl_iff, Set.mem_union,
    Set.mem_singleton_iff, Set.mem_range]
  tauto

theorem stoppers_nPas_subset_nPcons :
    stoppers .nPas ⊆ stoppers .nPcons := by
  intro tk ht
  simp [stoppers] at ht ⊢
  tauto

theorem asT_notin_stoppers_nPas :
    (.asT : Token) ∉ stoppers .nPas := by
  simp [stoppers]

theorem nPas_succ
    (i0 sfx : List (Token × Locs)) (i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers .nPas)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPas)
    (hconsSame : ∀ (i2 : List (Token × Locs)) (rc : List CmlPT)
      (eo2 : Option (Locs × List HolChar)),
      (i2 ≠ [] → (holHd i2).1 ∈ stoppers .nPcons) →
      (i2 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons) →
      PegEval cmlPEG (i0, pnt .nPcons) (.success i2 rc eo2) →
      PegEval cmlPEG (i0 ++ sfx, pnt .nPcons) (.success (i2 ++ sfx) rc eo2))
    (hconsShort : ∀ (iV : List (Token × Locs)), iV.length < i0.length →
      ∀ (i2 : List (Token × Locs)) (rc : List CmlPT)
        (eo2 : Option (Locs × List HolChar)),
        (i2 ≠ [] → (holHd i2).1 ∈ stoppers .nPcons) →
        (i2 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPcons) →
        PegEval cmlPEG (iV, pnt .nPcons) (.success i2 rc eo2) →
        PegEval cmlPEG (iV ++ sfx, pnt .nPcons) (.success (i2 ++ sfx) rc eo2))
    (h : PegEval cmlPEG (i0, .nt (mkNT .nPas) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nPas) id)
      (.success (i ++ sfx) r eo) := by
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
    exact hstxCons ⟨(by
      rw [hi2]
      exact hh.1), hh.2⟩
  rw [peg_try_success_iff] at htry
  rcases htry with ⟨flT, feT, hinnerFail, hi1, hrtry, heo1⟩ |
    ⟨iV, rV, eoV, hinnerSucc, hi1, hrtry, heo1⟩
  · rw [hi1] at hpcons
    have hi0_ne : i0 ≠ [] := by
      intro hnil
      subst hnil
      have hlt := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPcons) id)
        [] i2 rc eo2 notPeg0_nPcons (by simpa [pnt] using hpcons)
      simp at hlt
    have hinnerFailExt : ∃ fl' fe',
        PegEval cmlPEG (i0 ++ sfx, seqlCml [pnt .nV, tokeq .asT] id)
          (.failure fl' fe') := by
      rw [peg_seql_cons_failure_iff] at hinnerFail
      rcases hinnerFail with hnvFail | ⟨iF, rg, eoF, hnv, htailFail⟩
      · cases i0 with
        | nil => exact absurd rfl hi0_ne
        | cons hd rest =>
          obtain ⟨tk, l⟩ := hd
          exact nV_asT_seql_fail_head_append (tk := tk) (l := l) (rest := rest)
            (fl := flT) (fe := feT) (sfx := sfx) (by simpa [pnt] using hnvFail)
      · rw [peg_seql_single_failure_iff] at htailFail
        rw [pegEval_tokeq_failure] at htailFail
        rcases htailFail with ⟨h, rest, hiF, hne, _, _⟩ | ⟨hiF, _, _⟩
        · exact nV_asT_seql_fail_tail_cons_append
            (i0 := i0) (iF := iF) (tk := h.1) (l := h.2) (rest := rest)
            (sfx := sfx) (hnv := by simpa [pnt] using hnv) hiF hne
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
          have hne_sfx : ∀ (tk : Token) (l : Locs)
              (rest : List (Token × Locs)),
              sfx = (tk, l) :: rest → tk ≠ .asT := by
            intro tk l rest hsfx heq
            have hmem := hstx ⟨hi_empty, by simp [hsfx]⟩
            have hhead : (holHd sfx).1 = tk := by
              rw [hsfx]
              simp [holHd]
            rw [hhead, heq] at hmem
            exact asT_notin_stoppers_nPas hmem
          exact nV_asT_seql_fail_tail_nil_append
            (i0 := i0) (iF := iF) (sfx := sfx)
            (hnv := by simpa [pnt] using hnv) hiF hne_sfx
    obtain ⟨fl', fe', hinnerFailExt'⟩ := hinnerFailExt
    have htryExt : PegEval cmlPEG (i0 ++ sfx,
        tryCml (seqlCml [pnt .nV, tokeq .asT] id))
        (.success (i0 ++ sfx) [] (some (fl', fe'))) :=
      peg_try_success_of_fail cmlPEG
        (seqlCml [pnt .nV, tokeq .asT] id) hinnerFailExt'
    have hpconsExt : PegEval cmlPEG (i0 ++ sfx, pnt .nPcons)
        (.success (i ++ sfx) rc eo2) := by
      have h := hconsSame i2 rc eo2 hst2 hstx2
        (by simpa [pnt] using hpcons)
      simpa [hi2, pnt] using h
    have htail : PegEval cmlPEG (i0 ++ sfx, seqlCml [pnt .nPcons] id)
        (.success (i ++ sfx) rc none) := by
      have hs := peg_seql_single_success cmlPEG (pnt .nPcons) id hpconsExt
      simpa using hs
    apply peg_nt_of_rule cmlPEG_rules_nPas
    rw [nPasRule_unfold, pegEval_seqlCml_cons_some, heo]
    refine ⟨i0 ++ sfx, [], rc, some (fl', fe'), htryExt, htail, ?_⟩
    simp [hr', hrtry]
  · obtain ⟨eoV', hinnerSuccExt⟩ :=
      nV_asT_seql_succ_result i0 sfx iV rV eoV hinnerSucc
    have htryExt : PegEval cmlPEG (i0 ++ sfx,
        tryCml (seqlCml [pnt .nV, tokeq .asT] id))
        (.success (iV ++ sfx) rV eoV') :=
      peg_try_success_of_success cmlPEG
        (seqlCml [pnt .nV, tokeq .asT] id) hinnerSuccExt
    have hiV_lt : iV.length < i0.length :=
      nV_asT_seql_success_length_lt hinnerSucc
    rw [hi1] at hpcons
    have hpconsExt : PegEval cmlPEG (iV ++ sfx, pnt .nPcons)
        (.success (i ++ sfx) rc eo2) := by
      have h := hconsShort iV hiV_lt i2 rc eo2 hst2 hstx2
        (by simpa [pnt] using hpcons)
      simpa [hi2, pnt] using h
    have htail : PegEval cmlPEG (iV ++ sfx, seqlCml [pnt .nPcons] id)
        (.success (i ++ sfx) rc none) := by
      have hs := peg_seql_single_success cmlPEG (pnt .nPcons) id hpconsExt
      simpa using hs
    apply peg_nt_of_rule cmlPEG_rules_nPas
    rw [nPasRule_unfold, pegEval_seqlCml_cons_some, heo]
    refine ⟨iV ++ sfx, rV, rc, eoV', htryExt, htail, ?_⟩
    simp [hr', hrtry]

theorem nPbase_failure_of_notin {i : List (Token × Locs)}
    (hstop : i ≠ [] →
      (holHd i).1 ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)]) :
    ∃ fl fe, PegEval cmlPEG (i, pnt .nPbase) (.failure fl fe) := by
  cases i with
  | nil =>
    have hmem : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
    obtain ⟨fl, fe, hf⟩ := notPeg0PegEvalNilNone (.nt (mkNT .nPbase) id) cmlPEG
      ⟨notPeg0_nPbase, hmem, PEG_wellformed⟩
    exact ⟨fl, fe, by simpa [pnt] using hf⟩
  | cons hd rest =>
    obtain ⟨tk, l⟩ := hd
    have hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPbase)] := by
      simpa [holHd] using hstop (by simp)
    have hmem : (.nt (mkNT .nPbase) id) ∈ Gexprs cmlPEG := by ntsMem
    obtain ⟨fl, fe, hf⟩ := peg_respects_firstSets (mkNT .nPbase) rest tk l
      ⟨hnot, notPeg0_nPbase, hmem⟩
    exact ⟨fl, fe, by simpa [pnt] using hf⟩

end Flapjack.CakeParser
