module

public import Flapjack.CakeParser.PegFirstSets
public import Flapjack.CakeParser.PegCompleteNullable
public import Flapjack.CakeParser.PegCmlRules

@[expose] public section

/-! Counterpart for the input-monotonicity half of the pinned original
`cakeml/compiler/parsing/proofs/pegCompleteScript.sml`.

`nTyOplist_input_monotone` (`:1105`) is the repetition-list monotonicity that
HOL proves by induction on the list of parsed type operators, using
`nTyOp_input_monotone'` for the head and the stop set `stoppers nDType` for the
empty-tail case.  The `Gexprs` membership HOL reads off its computed
`PEG_exprs` set comes from the ported `NTS_in_PEG_exprs` table.
-/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- HOL types are always inhabited; this instance lets the reviewed `holHd`
    stand for HOL's total `HD` on token spans. -/
instance : Nonempty Token := ⟨.newlineT⟩

/-- Every grammar key's `Gexprs` membership, read off the ported
    `NTS_in_PEG_exprs` conjunction table. -/
macro "ntsMem" : tactic => `(tactic| (
  have hnts := NTS_in_PEG_exprs
  tauto))

/-- Original `nTyOplist_input_monotone` (`pegCompleteScript.sml:1105`): a
    repetition of `nTyOp` parses whose tail stops at `stoppers nDType` still
    parses the same type operators when the rest of the input is extended.
    HOL proves it by induction on the parse list: the empty list keeps its
    failure (`not_peg0_peg_eval_NIL_NONE` on empty input,
    `peg_respects_firstSets` when the extension starts with a stop token, and
    rule expansion otherwise), and the cons case replays the head through
    `nTyOp_input_monotone'` and the tail through the induction hypothesis. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "nTyOplist_input_monotone"]
theorem nTyOplist_input_monotone
    (pts : List (List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs)))
    (res : Locs × List HolChar)
    (i0 i sfx : List (Token × Locs))
    (h1 : PegEvalList cmlPEG (i0, .nt (mkNT .nTyOp) id) (i, pts, res))
    (h2 : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType) :
    ∃ res', PegEvalList cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id) (i ++ sfx, pts, res') := by
  induction pts generalizing res i0 i sfx with
  | nil =>
    cases h1 with
    | listNil e s fl fe hpe =>
      cases i0 with
      | nil =>
        cases sfx with
        | nil =>
          obtain ⟨fl', fe', hf⟩ := notPeg0PegEvalNilNone (.nt (mkNT .nTyOp) id) cmlPEG
            ⟨notPeg0_nTyOp, by ntsMem, PEG_wellformed⟩
          exact ⟨(fl', fe'), PegEvalList.listNil _ [] fl' fe' hf⟩
        | cons hd tl =>
          obtain ⟨t, l⟩ := hd
          have hstop : (holHd ((t, l) :: tl)).1 ∈ stoppers .nDType := h2 ⟨rfl, by simp⟩
          have hns : t ∉ firstSet cmlG [Symbol.nt (mkNT .nTyOp)] := by
            simpa [holHd, stoppers] using hstop
          obtain ⟨fl', fe', hf⟩ := peg_respects_firstSets (Sum.inl .nTyOp) tl t l
            ⟨hns, notPeg0_nTyOp, by ntsMem⟩
          exact ⟨(fl', fe'), PegEvalList.listNil _ _ fl' fe' hf⟩
      | cons hd tl =>
        obtain ⟨h, l⟩ := hd
        exact ⟨(fl, fe), PegEvalList.listNil _ _ fl fe
          (nTyOp_failure_append h l tl sfx fl fe hpe)⟩
  | cons pt pts ih =>
    cases h1 with
    | listCons e eo0 eo s0 s1 s2 c cs hpe hrest =>
      have hmono := nTyOp_input_monotone' i0 s1 pt eo0 sfx hpe
      have hpe' : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id)
          (.success (s1 ++ sfx) pt eo0) := (hmono _).mpr rfl
      obtain ⟨res', hres'⟩ := ih res s1 i sfx hrest h2
      exact ⟨res', PegEvalList.listCons _ _ _ _ _ _ pt pts hpe' hres'⟩

/-- Original `peg_respects_firstSets'` (`pegCompleteScript.sml:996`): a
    successful non-`Peg0` reachable nonterminal parse puts its first token in
    its first set. HOL takes the contrapositive of `peg_respects_firstSets` and
    applies determinism; the Lean proof follows the same route. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_respects_firstSets'"]
theorem peg_respects_firstSets' (eo : Option (Locs × List HolChar))
    (res : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (sfx : List (Token × Locs)) (N : Sum Nonterminal Nat) (rest : List (Token × Locs))
    (l : Locs) (t : Token)
    (h : PegEval cmlPEG ((t, l) :: rest, .nt N id) (.success sfx res eo) ∧
      (.nt N id) ∈ Gexprs cmlPEG ∧ ¬ Peg0 cmlPEG (.nt N id)) :
    t ∈ firstSet cmlG [Symbol.nt N] := by
  obtain ⟨h1, h2, h3⟩ := h
  by_contra hnot
  obtain ⟨fl, fe, hf⟩ := peg_respects_firstSets N rest t l ⟨hnot, h3, h2⟩
  have hdet := (peg_deterministic cmlPEG).1 ((t, l) :: rest) (.nt N id)
    (.success sfx res eo) h1
  exact absurd ((hdet (.failure fl fe)).mp hf) (by simp)

/-- Original `peg_eval_TyOp_LparT[local,simp]` (`pegCompleteScript.sml:1131`):
    `nTyOp` cannot succeed on an input starting with `(`. HOL derives it from
    `peg_respects_firstSets'`; the Lean proof is the same argument with the
    ported `NTS_in_PEG_exprs` membership and `notPeg0_nTyOp`. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "peg_eval_TyOp_LparT"]
theorem pegEvalTyOpLparT (loc : Locs) (i0 : List (Token × Locs))
    (i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
    (eo : Option (Locs × List HolChar)) :
    PegEval cmlPEG ((.lparT, loc) :: i0, .nt (mkNT .nTyOp) id) (.success i r eo) ↔
      False := by
  constructor
  · intro h
    have hmem : (.lparT : Token) ∈ firstSet cmlG [Symbol.nt (mkNT .nTyOp)] :=
      peg_respects_firstSets' eo r i (Sum.inl .nTyOp) i0 loc .lparT
        ⟨h, by ntsMem, notPeg0_nTyOp⟩
    simp [firstSet_nTyOp] at hmem
  · intro h
    exact False.elim h

/-- A list whose `map` is a concatenation splits into a preimage prefix and
    suffix, matching HOL's `MAP_EQ_APPEND` rewrites. -/
theorem map_eq_append_split {α β : Type} (f : α → β) :
    ∀ (l : List α) (a b : List β), l.map f = a ++ b →
      ∃ l1 l2, l = l1 ++ l2 ∧ l1.map f = a ∧ l2.map f = b := by
  intro l a
  induction a generalizing l with
  | nil =>
    intro b h
    exact ⟨[], l, by simp, rfl, h⟩
  | cons a0 a' ih =>
    intro b h
    cases l with
    | nil => simp at h
    | cons x xs =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨l1, l2, hl, hl1, hl2⟩ := ih xs b h2
      exact ⟨x :: l1, l2, by simp [hl], by simp [h1, hl1], hl2⟩

/-- The grammar's `nEapp` production: an applied expression is an applied
    expression followed by a base expression, or a base expression. -/
theorem cmlG_lookup_Eapp :
    cmlG.rules.lookup (mkNT .nEapp) =
      some (fun rhs : List (Flapjack.Misc.Grammar.Symbol Token Nonterminal) =>
        rhs = [.nt (mkNT .nEapp), .nt (mkNT .nEbase)] ∨
          rhs = [.nt (mkNT .nEbase)]) := by
  simp only [cmlG, HolFiniteMapExact.updateListEq, HolFiniteMapExact.empty,
    FUPDATE_LIST_HOL_cons, FUPDATE_LIST_HOL_nil, FUPDATE_HOL, mkNT]
  simp

/-! ## Type input monotonicity -/

private abbrev TPT := Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs

private def TypeMonoSet : Set Nonterminal :=
  {.nTypeList2, .nTypeList1, .nType, .nPType, .nDType, .nTbase}

private def TypeMonoAt (N : Nonterminal) (i0 : List (Token × Locs)) : Prop :=
  N ∈ TypeMonoSet →
    ∀ (i : List (Token × Locs)) (r : List TPT) (sfx : List (Token × Locs))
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

private theorem ntRuleEval {n : Nonterminal} {rule : CmlRule}
    {i0 : List (Token × Locs)} {i : List (Token × Locs)} {r : List TPT}
    {eo : Option (Locs × List HolChar)}
    (hlook : cmlPEG.rules.lookup (mkNT n) = some rule)
    (h : PegEval cmlPEG (i0, .nt (mkNT n) id) (.success i r eo)) :
    PegEval cmlPEG (i0, rule) (.success i r eo) := by
  rw [peg_eval_NT_SOME] at h
  obtain ⟨r0, rule', hr, hlook', hpe⟩ := h
  rw [hlook] at hlook'
  obtain rfl := Option.some.inj hlook'
  simpa [hr] using hpe

private theorem ntEvalOfRule {n : Nonterminal} {rule : CmlRule}
    {i0 : List (Token × Locs)} {i : List (Token × Locs)} {r : List TPT}
    {eo : Option (Locs × List HolChar)}
    (hlook : cmlPEG.rules.lookup (mkNT n) = some rule)
    (h : PegEval cmlPEG (i0, rule) (.success i r eo)) :
    PegEval cmlPEG (i0, .nt (mkNT n) id) (.success i r eo) := by
  rw [peg_eval_NT_SOME]
  exact ⟨r, rule, rfl, hlook, h⟩

private theorem typeMono_nTypeList2 (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTypeList2 i0) : TypeMonoAt .nTypeList2 i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := ntRuleEval cmlPEG_rules_nTypeList2 h
  rw [nTypeList2Rule, pegEval_seqlCml_cons_some] at hpe
  obtain ⟨i1, rh, rt, eo1, h1, h2, hr⟩ := hpe
  have h1nt : PegEval cmlPEG (i0, .nt (mkNT .nType) id) (.success i1 rh eo1) := by
    simpa [pnt] using h1
  rw [pegEval_seqlCml_cons_some] at h2
  obtain ⟨j1, cTree, restTree, ec, hcomma, h3, hr2⟩ := h2
  rw [pegEval_tokeq_success] at hcomma
  obtain ⟨cl, i2, hi1, hj1, hcTree, hec⟩ := hcomma
  rw [pegEval_seqlCml_single] at h3
  obtain ⟨i3, r3, eo3, hnt1, hi_eq, hr3, heo3⟩ := h3
  have hnt1nt : PegEval cmlPEG (i2, .nt (mkNT .nTypeList1) id)
      (.success i3 r3 eo3) := by
    simpa [pnt, hj1] using hnt1
  have hrest : restTree = r3 := by simpa using hr3
  have hrt_old : rt = cTree ++ r3 := by
    rw [hr2, hrest]
    simp
  have hcomma_stop : (.commaT : Token) ∈ stoppers .nType := by
    simp [stoppers, firstSet_nTyOp]
  have hst_type : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nType := by
    intro _
    rw [hi1]
    simpa [holHd] using hcomma_stop
  have hstx_type : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
    intro hh
    have hne : i1 ≠ [] := by
      rw [hi1]
      simp
    exact absurd hh.1 hne
  have hrank_type : ntRank (mkNT .nType) < ntRank (mkNT .nTypeList2) := by
    simp [ntRank]
  have h1ext := ih .nType i0 (typeMeasure_lt_of_le hrank_type (le_refl _))
    (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_type hstx_type h1nt
  have hlt1 := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nType) id) i0 i1
    rh eo1 notPeg0_nType h1nt
  have hi2lt : i2.length < i1.length := by
    rw [hi1]
    simp
  have hle2 : i2.length ≤ i0.length := by omega
  have hStopEq : stoppers .nTypeList1 = stoppers .nTypeList2 := by
    simp [stoppers]
  have hst_nt1 : i3 ≠ [] → (holHd i3).1 ∈ stoppers .nTypeList1 := by
    intro hne
    have hi_ne : i ≠ [] := by
      rw [hi_eq]
      exact hne
    have hmem := hst hi_ne
    simpa [hi_eq, hStopEq] using hmem
  have hstx_nt1 : i3 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList1 := by
    intro hh
    have hh' : i = [] ∧ sfx ≠ [] := by
      constructor
      · rw [hi_eq]
        exact hh.1
      · exact hh.2
    have hmem := hstx hh'
    simpa [hi_eq, hStopEq] using hmem
  have hrank_nt1 : ntRank (mkNT .nTypeList1) < ntRank (mkNT .nTypeList2) := by
    simp [ntRank]
  have hnt1ext := ih .nTypeList1 i2 (typeMeasure_lt_of_le hrank_nt1 hle2)
    (by simp [TypeMonoSet]) i3 r3 sfx eo3 hst_nt1 hstx_nt1 hnt1nt
  rw [heo3]
  have hcomma_ext : PegEval cmlPEG (i1 ++ sfx, tokeq .commaT)
      (.success (i2 ++ sfx) cTree none) := by
    rw [pegEval_tokeq_success]
    refine ⟨cl, i2 ++ sfx, ?_, rfl, hcTree, rfl⟩
    rw [hi1]
    simp
  have h3ext : PegEval cmlPEG (i2 ++ sfx, seqlCml [pnt .nTypeList1] id)
      (.success (i ++ sfx) r3 none) := by
    rw [pegEval_seqlCml_single]
    refine ⟨i3 ++ sfx, r3, eo3, ?_, ?_, ?_, rfl⟩
    · simpa [pnt] using hnt1ext
    · rw [hi_eq]
    · rfl
  have h2ext : PegEval cmlPEG (i1 ++ sfx,
      seqlCml [tokeq .commaT, pnt .nTypeList1] id)
      (.success (i ++ sfx) (cTree ++ r3) none) := by
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i2 ++ sfx, cTree, r3, none, hcomma_ext, h3ext, ?_⟩
    simp
  apply ntEvalOfRule cmlPEG_rules_nTypeList2
  rw [nTypeList2Rule, pegEval_seqlCml_cons_some]
  refine ⟨i1 ++ sfx, rh, cTree ++ r3, eo1, ?_, ?_, ?_⟩
  · simpa [pnt] using h1ext
  · simpa using h2ext
  · rw [hr, hrt_old]

private theorem pegEval_choice_sumID {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (i0 : List (α × Locs)) (s1 s2 : PegSym α β (List δ) ε)
    (i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, .choice s1 s2 sumID) (.success i r eo)) :
    (∃ eo1, PegEval G (i0, s1) (.success i r eo1)) ∨
      ∃ eo1, PegEval G (i0, s2) (.success i r eo1) := by
  rw [peg_eval_choice] at h
  rcases h with ⟨sr, h1, hs, hx⟩ | ⟨i2, r2, eo2, fl, fe, h1, h2, hx⟩ |
    ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩
  · cases sr with
    | success a b c =>
      simp only [resultmap, PegResult.success.injEq] at hx
      obtain ⟨rfl, hr, -⟩ := hx
      simp only [sumID] at hr
      subst hr
      exact Or.inl ⟨c, h1⟩
    | failure fl fe => simp [isSuccess] at hs
  · simp only [PegResult.success.injEq] at hx
    obtain ⟨rfl, hr, -⟩ := hx
    simp only [sumID] at hr
    subst hr
    exact Or.inr ⟨eo2, h2⟩
  · exact absurd hx (by simp)

private theorem pegEval_choicelCml_success_same {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (l : List (PegSym α β (List δ) ε))
    (i0 i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, choicelCml l) (.success i r eo)) :
    ∃ a ∈ l, ∃ eo1, PegEval G (i0, a) (.success i r eo1) := by
  revert i0 i r eo
  induction l with
  | nil =>
    intro i0 i r eo h
    simp only [choicelCml] at h
    exact absurd h (pegEval_notEmpty_fail G i0 i r eo)
  | cons a t ih =>
    intro i0 i r eo h
    simp only [choicelCml] at h
    rcases pegEval_choice_sumID G i0 a (choicelCml t) i r eo h with ⟨eo1, h1⟩ | ⟨eo1, h1⟩
    · exact ⟨a, List.mem_cons_self .., eo1, h1⟩
    · obtain ⟨b, hb, eo2, hb'⟩ := ih i0 i r eo1 h1
      exact ⟨b, List.mem_cons_of_mem _ hb, eo2, hb'⟩

private theorem seqlCml_single_fail_iff {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) (f : List δ → List δ)
    (i0 : List (α × Locs)) (fl : Locs) (fe : ε) :
    PegEval G (i0, seqlCml [s] f) (.failure fl fe) ↔
      PegEval G (i0, s) (.failure fl fe) := by
  rw [seqlCml_eq_rawSeql]
  simp only [rawSeql, List.foldr_cons, List.foldr_nil]
  rw [pegfCml, peg_eval_seq_NONE]
  constructor
  · rintro (h1 | ⟨i, r, eo, h1, hempty⟩)
    · rw [peg_eval_seq_NONE] at h1
      rcases h1 with h1 | ⟨i, r, eo, h1, hempty⟩
      · exact h1
      · rw [peg_eval_empty] at hempty
        cases hempty
    · rw [peg_eval_empty] at hempty
      cases hempty
  · intro h
    exact Or.inl ((peg_eval_seq_NONE G i0 s (.empty []) (· ++ ·) fl fe).mpr (Or.inl h))

private theorem commaT_mem_stoppers_nType : (.commaT : Token) ∈ stoppers .nType := by
  simp [stoppers, firstSet_nTyOp]

private theorem seqlComma_fail {i : List (Token × Locs)} {fl : Locs}
    {fe : List HolChar}
    (hf : PegEval cmlPEG (i, tokeq .commaT) (.failure fl fe)) :
    PegEval cmlPEG (i, seqlCml [tokeq .commaT, pnt .nTypeList1] id)
      (.failure fl fe) := by
  exact (pegEval_seqlCml_cons_all (.failure fl fe) cmlPEG i (tokeq .commaT)
    [pnt .nTypeList1] id).mpr ⟨.failure fl fe, hf, Or.inl ⟨fl, fe, rfl, rfl⟩⟩

private theorem seqlArrow_fail {i : List (Token × Locs)} {fl : Locs}
    {fe : List HolChar}
    (hf : PegEval cmlPEG (i, tokeq .arrowT) (.failure fl fe)) :
    PegEval cmlPEG (i, seqlCml [tokeq .arrowT, pnt .nType] id)
      (.failure fl fe) := by
  exact (pegEval_seqlCml_cons_all (.failure fl fe) cmlPEG i (tokeq .arrowT)
    [pnt .nType] id).mpr ⟨.failure fl fe, hf, Or.inl ⟨fl, fe, rfl, rfl⟩⟩

private theorem tokeqComma_fail_of_stopper (i sfx : List (Token × Locs))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers .nTypeList1)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList1) :
    ∃ fl fe, PegEval cmlPEG (i ++ sfx, tokeq .commaT) (.failure fl fe) := by
  cases i with
  | nil =>
    cases sfx with
    | nil =>
      refine ⟨eof, cmlPEG.tokEof, ?_⟩
      rw [pegEval_tokeq_failure]
      exact Or.inr ⟨rfl, rfl, rfl⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hmem := hstx ⟨rfl, by simp⟩
      simp [holHd, stoppers] at hmem
      refine ⟨l, cmlPEG.tokFalse, ?_⟩
      rw [pegEval_tokeq_failure]
      exact Or.inl ⟨(tk, l), tl, rfl, by tauto, rfl, rfl⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem := hst (by simp)
    simp [holHd, stoppers] at hmem
    refine ⟨l, cmlPEG.tokFalse, ?_⟩
    rw [pegEval_tokeq_failure]
    exact Or.inl ⟨(tk, l), tl ++ sfx, rfl, by tauto, rfl, rfl⟩

private theorem typeMono_nTypeList1 (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTypeList1 i0) : TypeMonoAt .nTypeList1 i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := ntRuleEval cmlPEG_rules_nTypeList1 h
  rw [nTypeList1Rule, pegEval_seqlCml_cons_some] at hpe
  obtain ⟨i1, rh, rt, eo1, h1, h2, hr⟩ := hpe
  have h1nt : PegEval cmlPEG (i0, .nt (mkNT .nType) id) (.success i1 rh eo1) := by
    simpa [pnt] using h1
  rw [pegEval_seqlCml_single] at h2
  obtain ⟨i2, rtry, eo2, htry, hi2, hrt2, heo⟩ := h2
  have hrt_eq : rt = rtry := by simpa using hrt2
  rw [heo]
  rw [pegEval_try] at htry
  rcases htry with ⟨flT, feT, hinnerFail, htryEq⟩ |
    ⟨i3, r3, eo3, hinnerSucc, htryEq⟩
  · simp only [PegResult.success.injEq] at htryEq
    obtain ⟨hi21, hrtry0, -⟩ := htryEq
    have hi1eq : i = i1 := hi2.trans hi21
    have hrt0 : rt = [] := by
      rw [hrt_eq, hrtry0]
    have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nTypeList1 := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi1eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi1eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList1 := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := by
        constructor
        · rw [hi1eq]
          exact hh.1
        · exact hh.2
      exact hstx hh'
    have hsub : stoppers .nTypeList1 ⊆ stoppers .nType := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto
    have hst_type : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nType := by
      intro hne
      exact hsub (hst1 hne)
    have hstx_type : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      exact hsub (hstx1 hh)
    have hrank_type : ntRank (mkNT .nType) < ntRank (mkNT .nTypeList1) := by
      simp [ntRank]
    have h1ext := ih .nType i0 (typeMeasure_lt_of_le hrank_type (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_type hstx_type h1nt
    obtain ⟨fl', fe', htokfail⟩ := tokeqComma_fail_of_stopper i1 sfx hst1 hstx1
    have hinnerFail' := seqlComma_fail htokfail
    have htry_ext : PegEval cmlPEG (i1 ++ sfx,
        tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id))
        (.success (i1 ++ sfx) [] (optmax maxErr (some (fl', fe')) none)) := by
      exact (pegEval_try _ cmlPEG (i1 ++ sfx) _).mpr
        (Or.inl ⟨fl', fe', hinnerFail', rfl⟩)
    apply ntEvalOfRule cmlPEG_rules_nTypeList1
    rw [nTypeList1Rule, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
    · simpa [pnt] using h1ext
    · rw [hi1eq, hrt0]
      rw [pegEval_seqlCml_single]
      refine ⟨i1 ++ sfx, [], optmax maxErr (some (fl', fe')) none, ?_, rfl, rfl, rfl⟩
      exact htry_ext
    · exact hr
  · simp only [PegResult.success.injEq] at htryEq
    obtain ⟨hi23, hrtry3, heo23⟩ := htryEq
    rw [pegEval_seqlCml_cons_some] at hinnerSucc
    obtain ⟨j1, cTree, restTree, ec, hcomma, h3, hr2⟩ := hinnerSucc
    rw [pegEval_tokeq_success] at hcomma
    obtain ⟨cl, i1tail, hi1, hj1, hcTree, hec⟩ := hcomma
    rw [pegEval_seqlCml_single] at h3
    obtain ⟨i3', r3', eo3', hnt1, hi3eq, hr3, heo3⟩ := h3
    have hrest3 : restTree = r3' := by simpa using hr3
    have hr3old : r3 = cTree ++ r3' := by
      rw [hr2, hrest3]
      simp
    have hi3final : i = i3' := hi2.trans (hi23.trans hi3eq)
    have hnt1nt : PegEval cmlPEG (i1tail, .nt (mkNT .nTypeList1) id)
        (.success i3' r3' eo3') := by
      simpa [pnt, hj1] using hnt1
    have hst_type : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nType := by
      intro _
      rw [hi1]
      simpa [holHd] using commaT_mem_stoppers_nType
    have hstx_type : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      have hne : i1 ≠ [] := by
        rw [hi1]
        simp
      exact absurd hh.1 hne
    have hrank_type : ntRank (mkNT .nType) < ntRank (mkNT .nTypeList1) := by
      simp [ntRank]
    have h1ext := ih .nType i0 (typeMeasure_lt_of_le hrank_type (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_type hstx_type h1nt
    have hst3 : i3' ≠ [] → (holHd i3').1 ∈ stoppers .nTypeList1 := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi3final]
        exact hne
      have hmem := hst hi_ne
      simpa [hi3final] using hmem
    have hstx3 : i3' = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTypeList1 := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := by
        constructor
        · rw [hi3final]
          exact hh.1
        · exact hh.2
      exact hstx hh'
    have hlt1 := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nType) id) i0 i1
      rh eo1 notPeg0_nType h1nt
    have hi1tail_lt : i1tail.length < i0.length := by
      rw [hi1] at hlt1
      simp at hlt1
      omega
    have hnt1ext := ih .nTypeList1 i1tail (typeMeasure_lt_of_lt hi1tail_lt)
      (by simp [TypeMonoSet]) i3' r3' sfx eo3' hst3 hstx3 hnt1nt
    have hcomma_ext : PegEval cmlPEG (i1 ++ sfx, tokeq .commaT)
        (.success (i1tail ++ sfx) cTree none) := by
      rw [pegEval_tokeq_success]
      refine ⟨cl, i1tail ++ sfx, ?_, rfl, hcTree, rfl⟩
      rw [hi1]
      simp
    have hnt1seql_ext : PegEval cmlPEG (i1tail ++ sfx,
        seqlCml [pnt .nTypeList1] id) (.success (i3' ++ sfx) r3' none) := by
      rw [pegEval_seqlCml_single]
      refine ⟨i3' ++ sfx, r3', eo3', ?_, rfl, rfl, rfl⟩
      simpa [pnt] using hnt1ext
    have hinner_ext : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tokeq .commaT, pnt .nTypeList1] id)
        (.success (i3' ++ sfx) (cTree ++ r3') none) := by
      rw [pegEval_seqlCml_cons_some]
      refine ⟨i1tail ++ sfx, cTree, r3', none, hcomma_ext, hnt1seql_ext, ?_⟩
      simp
    have htry_ext : PegEval cmlPEG (i1 ++ sfx,
        tryCml (seqlCml [tokeq .commaT, pnt .nTypeList1] id))
        (.success (i3' ++ sfx) rtry none) := by
      have heq : rtry = cTree ++ r3' := by
        rw [hrtry3, hr3old]
      rw [heq]
      exact (pegEval_try _ cmlPEG (i1 ++ sfx) _).mpr
        (Or.inr ⟨i3' ++ sfx, cTree ++ r3', none, hinner_ext, rfl⟩)
    apply ntEvalOfRule cmlPEG_rules_nTypeList1
    rw [nTypeList1Rule, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
    · simpa [pnt] using h1ext
    · rw [hi3final, hrt_eq]
      rw [pegEval_seqlCml_single]
      refine ⟨i3' ++ sfx, rtry, none, ?_, rfl, rfl, rfl⟩
      exact htry_ext
    · exact hr

private theorem arrowT_mem_stoppers_nPType : (.arrowT : Token) ∈ stoppers .nPType := by
  simp [stoppers, firstSet_nTyOp]

private theorem tokeqArrow_fail_of_stopper (i sfx : List (Token × Locs))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers .nType)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType) :
    ∃ fl fe, PegEval cmlPEG (i ++ sfx, tokeq .arrowT) (.failure fl fe) := by
  cases i with
  | nil =>
    cases sfx with
    | nil =>
      refine ⟨eof, cmlPEG.tokEof, ?_⟩
      rw [pegEval_tokeq_failure]
      exact Or.inr ⟨rfl, rfl, rfl⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hmem := hstx ⟨rfl, by simp⟩
      simp [holHd, stoppers] at hmem
      refine ⟨l, cmlPEG.tokFalse, ?_⟩
      rw [pegEval_tokeq_failure]
      exact Or.inl ⟨(tk, l), tl, rfl, by tauto, rfl, rfl⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem := hst (by simp)
    simp [holHd, stoppers] at hmem
    refine ⟨l, cmlPEG.tokFalse, ?_⟩
    rw [pegEval_tokeq_failure]
    exact Or.inl ⟨(tk, l), tl ++ sfx, rfl, by tauto, rfl, rfl⟩

private theorem typeMono_nType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nType i0) : TypeMonoAt .nType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := ntRuleEval cmlPEG_rules_nType h
  rw [nTypeRule, pegEval_seqlCml_cons_some] at hpe
  obtain ⟨i1, rh, rt, eo1, h1, h2, hr⟩ := hpe
  have h1nt : PegEval cmlPEG (i0, .nt (mkNT .nPType) id) (.success i1 rh eo1) := by
    simpa [pnt] using h1
  rw [pegEval_seqlCml_single] at h2
  obtain ⟨i2, rtry, eo2, htry, hi2, hrt2, heo⟩ := h2
  have hrt_eq : rt = rtry := by simpa using hrt2
  rw [heo]
  rw [pegEval_try] at htry
  rcases htry with ⟨flT, feT, hinnerFail, htryEq⟩ |
    ⟨i3, r3, eo3, hinnerSucc, htryEq⟩
  · simp only [PegResult.success.injEq] at htryEq
    obtain ⟨hi21, hrtry0, -⟩ := htryEq
    have hi1eq : i = i1 := hi2.trans hi21
    have hrt0 : rt = [] := by
      rw [hrt_eq, hrtry0]
    have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nType := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi1eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi1eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := by
        constructor
        · rw [hi1eq]
          exact hh.1
        · exact hh.2
      exact hstx hh'
    have hsub : stoppers .nType ⊆ stoppers .nPType := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto
    have hst_pt : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nPType := by
      intro hne
      exact hsub (hst1 hne)
    have hstx_pt : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType := by
      intro hh
      exact hsub (hstx1 hh)
    have hrank_pt : ntRank (mkNT .nPType) < ntRank (mkNT .nType) := by
      simp [ntRank]
    have h1ext := ih .nPType i0 (typeMeasure_lt_of_le hrank_pt (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_pt hstx_pt h1nt
    obtain ⟨fl', fe', htokfail⟩ := tokeqArrow_fail_of_stopper i1 sfx hst1 hstx1
    have hinnerFail' := seqlArrow_fail htokfail
    have htry_ext : PegEval cmlPEG (i1 ++ sfx,
        tryCml (seqlCml [tokeq .arrowT, pnt .nType] id))
        (.success (i1 ++ sfx) [] (optmax maxErr (some (fl', fe')) none)) := by
      exact (pegEval_try _ cmlPEG (i1 ++ sfx) _).mpr
        (Or.inl ⟨fl', fe', hinnerFail', rfl⟩)
    apply ntEvalOfRule cmlPEG_rules_nType
    rw [nTypeRule, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
    · simpa [pnt] using h1ext
    · rw [hi1eq, hrt0]
      rw [pegEval_seqlCml_single]
      refine ⟨i1 ++ sfx, [], optmax maxErr (some (fl', fe')) none, ?_, rfl, rfl, rfl⟩
      exact htry_ext
    · exact hr
  · simp only [PegResult.success.injEq] at htryEq
    obtain ⟨hi23, hrtry3, heo23⟩ := htryEq
    rw [pegEval_seqlCml_cons_some] at hinnerSucc
    obtain ⟨j1, cTree, restTree, ec, hcomma, h3, hr2⟩ := hinnerSucc
    rw [pegEval_tokeq_success] at hcomma
    obtain ⟨cl, i1tail, hi1, hj1, hcTree, hec⟩ := hcomma
    rw [pegEval_seqlCml_single] at h3
    obtain ⟨i3', r3', eo3', hnt1, hi3eq, hr3, heo3⟩ := h3
    have hrest3 : restTree = r3' := by simpa using hr3
    have hr3old : r3 = cTree ++ r3' := by
      rw [hr2, hrest3]
      simp
    have hi3final : i = i3' := hi2.trans (hi23.trans hi3eq)
    have hnt1nt : PegEval cmlPEG (i1tail, .nt (mkNT .nType) id)
        (.success i3' r3' eo3') := by
      simpa [pnt, hj1] using hnt1
    have hst_pt : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nPType := by
      intro _
      rw [hi1]
      simpa [holHd] using arrowT_mem_stoppers_nPType
    have hstx_pt : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType := by
      intro hh
      have hne : i1 ≠ [] := by
        rw [hi1]
        simp
      exact absurd hh.1 hne
    have hrank_pt : ntRank (mkNT .nPType) < ntRank (mkNT .nType) := by
      simp [ntRank]
    have h1ext := ih .nPType i0 (typeMeasure_lt_of_le hrank_pt (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_pt hstx_pt h1nt
    have hst3 : i3' ≠ [] → (holHd i3').1 ∈ stoppers .nType := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi3final]
        exact hne
      have hmem := hst hi_ne
      simpa [hi3final] using hmem
    have hstx3 : i3' = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := by
        constructor
        · rw [hi3final]
          exact hh.1
        · exact hh.2
      exact hstx hh'
    have hlt1 := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nPType) id) i0 i1
      rh eo1 notPeg0_nPType h1nt
    have hi1tail_lt : i1tail.length < i0.length := by
      rw [hi1] at hlt1
      simp at hlt1
      omega
    have hnt1ext := ih .nType i1tail (typeMeasure_lt_of_lt hi1tail_lt)
      (by simp [TypeMonoSet]) i3' r3' sfx eo3' hst3 hstx3 hnt1nt
    have hcomma_ext : PegEval cmlPEG (i1 ++ sfx, tokeq .arrowT)
        (.success (i1tail ++ sfx) cTree none) := by
      rw [pegEval_tokeq_success]
      refine ⟨cl, i1tail ++ sfx, ?_, rfl, hcTree, rfl⟩
      rw [hi1]
      simp
    have hnt1seql_ext : PegEval cmlPEG (i1tail ++ sfx,
        seqlCml [pnt .nType] id) (.success (i3' ++ sfx) r3' none) := by
      rw [pegEval_seqlCml_single]
      refine ⟨i3' ++ sfx, r3', eo3', ?_, rfl, rfl, rfl⟩
      simpa [pnt] using hnt1ext
    have hinner_ext : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tokeq .arrowT, pnt .nType] id)
        (.success (i3' ++ sfx) (cTree ++ r3') none) := by
      rw [pegEval_seqlCml_cons_some]
      refine ⟨i1tail ++ sfx, cTree, r3', none, hcomma_ext, hnt1seql_ext, ?_⟩
      simp
    have htry_ext : PegEval cmlPEG (i1 ++ sfx,
        tryCml (seqlCml [tokeq .arrowT, pnt .nType] id))
        (.success (i3' ++ sfx) rtry none) := by
      have heq : rtry = cTree ++ r3' := by
        rw [hrtry3, hr3old]
      rw [heq]
      exact (pegEval_try _ cmlPEG (i1 ++ sfx) _).mpr
        (Or.inr ⟨i3' ++ sfx, cTree ++ r3', none, hinner_ext, rfl⟩)
    apply ntEvalOfRule cmlPEG_rules_nType
    rw [nTypeRule, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
    · simpa [pnt] using h1ext
    · rw [hi3final, hrt_eq]
      rw [pegEval_seqlCml_single]
      refine ⟨i3' ++ sfx, rtry, none, ?_, rfl, rfl, rfl⟩
      exact htry_ext
    · exact hr

private theorem starT_mem_stoppers_nDType : (.starT : Token) ∈ stoppers .nDType := by
  simp [stoppers, firstSet_nTyOp]

private theorem seqlStar_fail {i : List (Token × Locs)} {fl : Locs}
    {fe : List HolChar}
    (hf : PegEval cmlPEG (i, tokeq .starT) (.failure fl fe)) :
    PegEval cmlPEG (i, seqlCml [tokeq .starT, pnt .nPType] id)
      (.failure fl fe) := by
  exact (pegEval_seqlCml_cons_all (.failure fl fe) cmlPEG i (tokeq .starT)
    [pnt .nPType] id).mpr ⟨.failure fl fe, hf, Or.inl ⟨fl, fe, rfl, rfl⟩⟩

private theorem tokeqStar_fail_of_stopper (i sfx : List (Token × Locs))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers .nPType)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType) :
    ∃ fl fe, PegEval cmlPEG (i ++ sfx, tokeq .starT) (.failure fl fe) := by
  cases i with
  | nil =>
    cases sfx with
    | nil =>
      refine ⟨eof, cmlPEG.tokEof, ?_⟩
      rw [pegEval_tokeq_failure]
      exact Or.inr ⟨rfl, rfl, rfl⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hmem := hstx ⟨rfl, by simp⟩
      simp [holHd, stoppers] at hmem
      refine ⟨l, cmlPEG.tokFalse, ?_⟩
      rw [pegEval_tokeq_failure]
      exact Or.inl ⟨(tk, l), tl, rfl, by tauto, rfl, rfl⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem := hst (by simp)
    simp [holHd, stoppers] at hmem
    refine ⟨l, cmlPEG.tokFalse, ?_⟩
    rw [pegEval_tokeq_failure]
    exact Or.inl ⟨(tk, l), tl ++ sfx, rfl, by tauto, rfl, rfl⟩

private theorem typeMono_nPType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nPType i0) : TypeMonoAt .nPType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := ntRuleEval cmlPEG_rules_nPType h
  rw [nPTypeRule, pegEval_seqlCml_cons_some] at hpe
  obtain ⟨i1, rh, rt, eo1, h1, h2, hr⟩ := hpe
  have h1nt : PegEval cmlPEG (i0, .nt (mkNT .nDType) id) (.success i1 rh eo1) := by
    simpa [pnt] using h1
  rw [pegEval_seqlCml_single] at h2
  obtain ⟨i2, rtry, eo2, htry, hi2, hrt2, heo⟩ := h2
  have hrt_eq : rt = rtry := by simpa using hrt2
  rw [heo]
  rw [pegEval_try] at htry
  rcases htry with ⟨flT, feT, hinnerFail, htryEq⟩ |
    ⟨i3, r3, eo3, hinnerSucc, htryEq⟩
  · simp only [PegResult.success.injEq] at htryEq
    obtain ⟨hi21, hrtry0, -⟩ := htryEq
    have hi1eq : i = i1 := hi2.trans hi21
    have hrt0 : rt = [] := by
      rw [hrt_eq, hrtry0]
    have hst1 : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nPType := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi1eq]
        exact hne
      have hmem := hst hi_ne
      simpa [hi1eq] using hmem
    have hstx1 : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := by
        constructor
        · rw [hi1eq]
          exact hh.1
        · exact hh.2
      exact hstx hh'
    have hsub : stoppers .nPType ⊆ stoppers .nDType := by
      intro t ht
      simp [stoppers] at ht ⊢
      tauto
    have hst_dt : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nDType := by
      intro hne
      exact hsub (hst1 hne)
    have hstx_dt : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType := by
      intro hh
      exact hsub (hstx1 hh)
    have hrank_dt : ntRank (mkNT .nDType) < ntRank (mkNT .nPType) := by
      simp [ntRank]
    have h1ext := ih .nDType i0 (typeMeasure_lt_of_le hrank_dt (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_dt hstx_dt h1nt
    obtain ⟨fl', fe', htokfail⟩ := tokeqStar_fail_of_stopper i1 sfx hst1 hstx1
    have hinnerFail' := seqlStar_fail htokfail
    have htry_ext : PegEval cmlPEG (i1 ++ sfx,
        tryCml (seqlCml [tokeq .starT, pnt .nPType] id))
        (.success (i1 ++ sfx) [] (optmax maxErr (some (fl', fe')) none)) := by
      exact (pegEval_try _ cmlPEG (i1 ++ sfx) _).mpr
        (Or.inl ⟨fl', fe', hinnerFail', rfl⟩)
    apply ntEvalOfRule cmlPEG_rules_nPType
    rw [nPTypeRule, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
    · simpa [pnt] using h1ext
    · rw [hi1eq, hrt0]
      rw [pegEval_seqlCml_single]
      refine ⟨i1 ++ sfx, [], optmax maxErr (some (fl', fe')) none, ?_, rfl, rfl, rfl⟩
      exact htry_ext
    · exact hr
  · simp only [PegResult.success.injEq] at htryEq
    obtain ⟨hi23, hrtry3, heo23⟩ := htryEq
    rw [pegEval_seqlCml_cons_some] at hinnerSucc
    obtain ⟨j1, cTree, restTree, ec, hcomma, h3, hr2⟩ := hinnerSucc
    rw [pegEval_tokeq_success] at hcomma
    obtain ⟨cl, i1tail, hi1, hj1, hcTree, hec⟩ := hcomma
    rw [pegEval_seqlCml_single] at h3
    obtain ⟨i3', r3', eo3', hnt1, hi3eq, hr3, heo3⟩ := h3
    have hrest3 : restTree = r3' := by simpa using hr3
    have hr3old : r3 = cTree ++ r3' := by
      rw [hr2, hrest3]
      simp
    have hi3final : i = i3' := hi2.trans (hi23.trans hi3eq)
    have hnt1nt : PegEval cmlPEG (i1tail, .nt (mkNT .nPType) id)
        (.success i3' r3' eo3') := by
      simpa [pnt, hj1] using hnt1
    have hst_dt : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nDType := by
      intro _
      rw [hi1]
      simpa [holHd] using starT_mem_stoppers_nDType
    have hstx_dt : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nDType := by
      intro hh
      have hne : i1 ≠ [] := by
        rw [hi1]
        simp
      exact absurd hh.1 hne
    have hrank_dt : ntRank (mkNT .nDType) < ntRank (mkNT .nPType) := by
      simp [ntRank]
    have h1ext := ih .nDType i0 (typeMeasure_lt_of_le hrank_dt (le_refl _))
      (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_dt hstx_dt h1nt
    have hst3 : i3' ≠ [] → (holHd i3').1 ∈ stoppers .nPType := by
      intro hne
      have hi_ne : i ≠ [] := by
        rw [hi3final]
        exact hne
      have hmem := hst hi_ne
      simpa [hi3final] using hmem
    have hstx3 : i3' = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nPType := by
      intro hh
      have hh' : i = [] ∧ sfx ≠ [] := by
        constructor
        · rw [hi3final]
          exact hh.1
        · exact hh.2
      exact hstx hh'
    have hlt1 := not_peg0_LENGTH_decreases cmlPEG (.nt (mkNT .nDType) id) i0 i1
      rh eo1 notPeg0_nDType h1nt
    have hi1tail_lt : i1tail.length < i0.length := by
      rw [hi1] at hlt1
      simp at hlt1
      omega
    have hnt1ext := ih .nPType i1tail (typeMeasure_lt_of_lt hi1tail_lt)
      (by simp [TypeMonoSet]) i3' r3' sfx eo3' hst3 hstx3 hnt1nt
    have hcomma_ext : PegEval cmlPEG (i1 ++ sfx, tokeq .starT)
        (.success (i1tail ++ sfx) cTree none) := by
      rw [pegEval_tokeq_success]
      refine ⟨cl, i1tail ++ sfx, ?_, rfl, hcTree, rfl⟩
      rw [hi1]
      simp
    have hnt1seql_ext : PegEval cmlPEG (i1tail ++ sfx,
        seqlCml [pnt .nPType] id) (.success (i3' ++ sfx) r3' none) := by
      rw [pegEval_seqlCml_single]
      refine ⟨i3' ++ sfx, r3', eo3', ?_, rfl, rfl, rfl⟩
      simpa [pnt] using hnt1ext
    have hinner_ext : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tokeq .starT, pnt .nPType] id)
        (.success (i3' ++ sfx) (cTree ++ r3') none) := by
      rw [pegEval_seqlCml_cons_some]
      refine ⟨i1tail ++ sfx, cTree, r3', none, hcomma_ext, hnt1seql_ext, ?_⟩
      simp
    have htry_ext : PegEval cmlPEG (i1 ++ sfx,
        tryCml (seqlCml [tokeq .starT, pnt .nPType] id))
        (.success (i3' ++ sfx) rtry none) := by
      have heq : rtry = cTree ++ r3' := by
        rw [hrtry3, hr3old]
      rw [heq]
      exact (pegEval_try _ cmlPEG (i1 ++ sfx) _).mpr
        (Or.inr ⟨i3' ++ sfx, cTree ++ r3', none, hinner_ext, rfl⟩)
    apply ntEvalOfRule cmlPEG_rules_nPType
    rw [nPTypeRule, pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
    · simpa [pnt] using h1ext
    · rw [hi3final, hrt_eq]
      rw [pegEval_seqlCml_single]
      refine ⟨i3' ++ sfx, rtry, none, ?_, rfl, rfl, rfl⟩
      exact htry_ext
    · exact hr

private theorem typeMono_nDType (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nDType i0) : TypeMonoAt .nDType i0 := by
  intro _hmem i r sfx eo hst hstx h
  have hpe := ntRuleEval cmlPEG_rules_nDType h
  rw [nDTypeRule, pegEval_seqlCml_cons_some] at hpe
  obtain ⟨i1, rh, rt, eo1, h1, h2, hr⟩ := hpe
  have h1nt : PegEval cmlPEG (i0, .nt (mkNT .nTbase) id) (.success i1 rh eo1) := by
    simpa [pnt] using h1
  rw [pegEval_seqlCml_single] at h2
  obtain ⟨i2, rpts, eo2, hrpt, hi2, hrt2, heo⟩ := h2
  have hrt_rpts : rt = rpts := by simpa using hrt2
  rw [heo]
  rw [peg_eval_rpt] at hrpt
  obtain ⟨il, list, err, hlist, hrptEq⟩ := hrpt
  simp only [PegResult.success.injEq] at hrptEq
  obtain ⟨hi2il, hrpts, -⟩ := hrptEq
  have hi_eq : i = il := hi2.trans hi2il
  have hlistnt : PegEvalList cmlPEG (i1, .nt (mkNT .nTyOp) id) (il, list, err) := by
    simpa [pnt] using hlist
  have hlist_i : PegEvalList cmlPEG (i1, .nt (mkNT .nTyOp) id) (i, list, err) := by
    simpa [hi_eq] using hlistnt
  have hst_tbase : i1 ≠ [] → (holHd i1).1 ∈ stoppers .nTbase := by
    intro _
    simp [stoppers]
  have hstx_tbase : i1 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nTbase := by
    intro _
    simp [stoppers]
  have hrank_tbase : ntRank (mkNT .nTbase) < ntRank (mkNT .nDType) := by
    simp [ntRank]
  have h1ext := ih .nTbase i0 (typeMeasure_lt_of_le hrank_tbase (le_refl _))
    (by simp [TypeMonoSet]) i1 rh sfx eo1 hst_tbase hstx_tbase h1nt
  obtain ⟨res', hlist_ext⟩ := nTyOplist_input_monotone list err i1 i sfx hlist_i hstx
  have hrpt_ext : PegEval cmlPEG (i1 ++ sfx,
      .rpt (pnt .nTyOp) List.flatten)
      (.success (i ++ sfx) (List.flatten list) (some res')) := by
    exact (peg_eval_rpt cmlPEG (i1 ++ sfx) (pnt .nTyOp) List.flatten
      (.success (i ++ sfx) (List.flatten list) (some res'))).mpr
      ⟨i ++ sfx, list, res', hlist_ext, rfl⟩
  have hrt_flat : rt = List.flatten list := by
    have hrpts' : rpts = List.flatten list := hrpts
    exact hrt_rpts.trans hrpts'
  have htail_ext : PegEval cmlPEG (i1 ++ sfx,
      seqlCml [.rpt (pnt .nTyOp) List.flatten] id)
      (.success (i ++ sfx) rt none) := by
    rw [hrt_flat]
    rw [pegEval_seqlCml_single]
    refine ⟨i ++ sfx, List.flatten list, some res', ?_, rfl, rfl, rfl⟩
    exact hrpt_ext
  apply ntEvalOfRule cmlPEG_rules_nDType
  rw [nDTypeRule, pegEval_seqlCml_cons_some]
  refine ⟨i1 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
  · simpa [pnt] using h1ext
  · exact htail_ext
  · exact hr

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

private theorem choicel_first {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (a : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (i0 i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (h : PegEval G (i0, a) (.success i r eo)) :
    PegEval G (i0, choicelCml (a :: t)) (.success i r eo) := by
  have hh := PegEval.choiceSuccess1 a (choicelCml t) i0 sumID i r eo h
  simpa [choicelCml, sumID] using hh

private theorem choicel_second {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (a : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (i0 i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε))
    (fl : Locs) (fe : ε)
    (hf : PegEval G (i0, a) (.failure fl fe))
    (ht : PegEval G (i0, choicelCml t) (.success i r eo)) :
    PegEval G (i0, choicelCml (a :: t))
      (.success i r (optmax maxErr (some (fl, fe)) eo)) := by
  have hh := PegEval.choiceSuccess2 a (choicelCml t) i0 i r eo sumID fl fe hf ht
  simpa [choicelCml, sumID] using hh

private theorem seqlCml_tok_fail_of_head (t : Token) (rest : List CmlRule)
    (f : List TPT → List TPT) (hd : Token × Locs) (tl : List (Token × Locs))
    (hne : hd.1 ≠ t) :
    PegEval cmlPEG (hd :: tl, seqlCml (tokeq t :: rest) f)
      (.failure hd.2 cmlPEG.tokFalse) := by
  have hfail : PegEval cmlPEG (hd :: tl, tokeq t) (.failure hd.2 cmlPEG.tokFalse) := by
    rw [pegEval_tokeq_failure]
    exact Or.inl ⟨hd, tl, rfl, hne, rfl, rfl⟩
  exact (pegEval_seqlCml_cons_all (.failure hd.2 cmlPEG.tokFalse) cmlPEG (hd :: tl)
    (tokeq t) rest f).mpr
    ⟨.failure hd.2 cmlPEG.tokFalse, hfail,
      Or.inl ⟨hd.2, cmlPEG.tokFalse, rfl, rfl⟩⟩

private theorem nTbA3_fail (hd : Token × Locs) (tl : List (Token × Locs))
    (h : isTyvarT hd.1 = false) :
    PegEval cmlPEG (hd :: tl, nTbA3) (.failure hd.2 cmlPEG.tokFalse) := by
  rw [nTbA3, peg_eval_tok_NONE]
  exact Or.inl ⟨hd, tl, rfl, rfl, rfl, h⟩

private theorem rparT_mem_stoppers_nType : (.rparT : Token) ∈ stoppers .nType := by
  simp [stoppers, firstSet_nTyOp]

private theorem rparT_mem_stoppers_nTypeList2 :
    (.rparT : Token) ∈ stoppers .nTypeList2 := by
  simp [stoppers, firstSet_nTyOp]

private theorem nTbA1_fail_of_nType_comma
    (l0 : Locs) (rest : List (Token × Locs)) (cl : Locs)
    (iComma : List (Token × Locs)) (rhType : List TPT)
    (eoType : Option (Locs × List HolChar))
    (hType : PegEval cmlPEG (rest, .nt (mkNT .nType) id)
      (.success ((.commaT, cl) :: iComma) rhType eoType)) :
    PegEval cmlPEG ((.lparT, l0) :: rest, nTbA1) (.failure cl cmlPEG.tokFalse) := by
  have hlp : PegEval cmlPEG ((.lparT, l0) :: rest, tokeq .lparT)
      (.success rest (mktokLf (.lparT, l0)) none) := by
    rw [pegEval_tokeq_success]
    exact ⟨l0, rest, rfl, rfl, rfl, rfl⟩
  have hrparFail : PegEval cmlPEG (((.commaT, cl) :: iComma), tokeq .rparT)
      (.failure cl cmlPEG.tokFalse) := by
    rw [pegEval_tokeq_failure]
    refine Or.inl ⟨(.commaT, cl), iComma, rfl, ?_, rfl, rfl⟩
    simp
  have hrparSeqlFail : PegEval cmlPEG (((.commaT, cl) :: iComma),
      seqlCml [tokeq .rparT] id) (.failure cl cmlPEG.tokFalse) := by
    exact (seqlCml_single_fail_iff cmlPEG (tokeq .rparT) id _ _ _).mpr hrparFail
  have htailFail : PegEval cmlPEG (rest,
      seqlCml [pnt .nType, tokeq .rparT] id) (.failure cl cmlPEG.tokFalse) := by
    exact (pegEval_seqlCml_cons_all (.failure cl cmlPEG.tokFalse) cmlPEG rest
      (pnt .nType) [tokeq .rparT] id).mpr
      ⟨.success ((.commaT, cl) :: iComma) rhType eoType,
        by simpa [pnt] using hType,
        Or.inr ⟨(.commaT, cl) :: iComma, rhType, eoType,
          .failure cl cmlPEG.tokFalse, rfl, hrparSeqlFail,
          Or.inl ⟨cl, cmlPEG.tokFalse, rfl, rfl⟩⟩⟩
  simpa [nTbA1] using
    ((pegEval_seqlCml_cons_all (.failure cl cmlPEG.tokFalse) cmlPEG
      ((.lparT, l0) :: rest) (tokeq .lparT) [pnt .nType, tokeq .rparT]
      (bindNT .nTbase)).mpr
      ⟨.success rest (mktokLf (.lparT, l0)) none, hlp,
        Or.inr ⟨rest, mktokLf (.lparT, l0), none, .failure cl cmlPEG.tokFalse,
          rfl, htailFail, Or.inl ⟨cl, cmlPEG.tokFalse, rfl, rfl⟩⟩⟩)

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
    (i : List (Token × Locs)) (r : List TPT) (eo : Option (Locs × List HolChar))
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

private theorem nTbA1_extend (i0 i : List (Token × Locs)) (r : List TPT)
    (sfx : List (Token × Locs)) (eoA : Option (Locs × List HolChar))
    (ih : TypeMonoBelow .nTbase i0)
    (hA : PegEval cmlPEG (i0, nTbA1) (.success i r eoA)) :
    PegEval cmlPEG (i0 ++ sfx, nTbA1) (.success (i ++ sfx) r eoA) := by
  rw [nTbA1, pegEval_seqlCml_cons_some] at hA
  obtain ⟨i1, rh, rt, eo1, hlp, hrest, hr1⟩ := hA
  rw [pegEval_seqlCml_cons_some] at hrest
  obtain ⟨i2, rhn, rtr, eo2, hnt, hrparSeql, hr2⟩ := hrest
  rw [pegEval_seqlCml_single] at hrparSeql
  obtain ⟨i3, rrp, eo3, hrpar, hi_i3, hrt_rrp, heoA⟩ := hrparSeql
  rw [pegEval_tokeq_success] at hlp
  obtain ⟨l0, rest0, hi0_eq, hi1_eq, hrhlp, heo1⟩ := hlp
  rw [pegEval_tokeq_success] at hrpar
  obtain ⟨l1, tailRpar, hi2_eq, hi3_eq, hrrp_eq, heo3⟩ := hrpar
  rw [heoA]
  have htailEq : tailRpar = i := by
    rw [← hi3_eq, ← hi_i3]
  have h2eq : i2 = (Token.rparT, l1) :: i := by
    rw [hi2_eq, htailEq]
  have hntnt : PegEval cmlPEG (rest0, .nt (mkNT .nType) id)
      (.success i2 rhn eo2) := by
    simpa [pnt, hi1_eq, hi2_eq] using hnt
  have hst_nt : ((Token.rparT, l1) :: i) ≠ [] →
      (holHd ((Token.rparT, l1) :: i)).1 ∈ stoppers .nType := by
    intro _
    simpa [holHd] using rparT_mem_stoppers_nType
  have hst_nt_i2 : i2 ≠ [] → (holHd i2).1 ∈ stoppers .nType := by
    intro hne
    have hmem := hst_nt (by
      rw [← h2eq]
      exact hne)
    simpa [h2eq] using hmem
  have hstx_nt : ((Token.rparT, l1) :: i) = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nType := by
    intro hh
    exact absurd hh.1 (by simp)
  have hstx_nt_i2 : i2 = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers .nType := by
    intro hh
    have hh' : ((Token.rparT, l1) :: i) = [] ∧ sfx ≠ [] := by
      constructor
      · rw [← h2eq]
        exact hh.1
      · exact hh.2
    exact hstx_nt hh'
  have hrest0_lt : rest0.length < i0.length := by
    rw [hi0_eq]
    simp
  have hntext := ih .nType rest0 (typeMeasure_lt_of_lt hrest0_lt)
    (by simp [TypeMonoSet]) i2 rhn sfx eo2 hst_nt_i2 hstx_nt_i2 hntnt
  have hlp_ext : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
      (.success (rest0 ++ sfx) rh none) := by
    rw [hi0_eq, hrhlp]
    simp only [List.cons_append]
    rw [pegEval_tokeq_success]
    exact ⟨l0, rest0 ++ sfx, rfl, rfl, rfl, rfl⟩
  have hrpar_ext : PegEval cmlPEG (i2 ++ sfx, tokeq .rparT)
      (.success (i ++ sfx) rrp none) := by
    rw [h2eq, hrrp_eq]
    simp only [List.cons_append]
    rw [pegEval_tokeq_success]
    exact ⟨l1, i ++ sfx, rfl, rfl, rfl, rfl⟩
  have hrrp_eq2 : rtr = rrp := by simpa using hrt_rrp
  have hrt_op : rt = rhn ++ rrp := by
    rw [hr2, hrrp_eq2]
    simp
  have hrpar_single_ext : PegEval cmlPEG (i2 ++ sfx,
      seqlCml [tokeq .rparT] id) (.success (i ++ sfx) rrp none) := by
    exact (pegEval_seqlCml_single cmlPEG (tokeq .rparT) id
      (i2 ++ sfx) (i ++ sfx) rrp none).mpr
      ⟨i ++ sfx, rrp, none, hrpar_ext, rfl, rfl, rfl⟩
  have hrest_ext : PegEval cmlPEG (rest0 ++ sfx,
      seqlCml [pnt .nType, tokeq .rparT] id)
      (.success (i ++ sfx) rt none) := by
    rw [hrt_op]
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i2 ++ sfx, rhn, rrp, eo2, ?_, ?_, ?_⟩
    · simpa [pnt] using hntext
    · exact hrpar_single_ext
    · simp
  rw [nTbA1, pegEval_seqlCml_cons_some]
  refine ⟨rest0 ++ sfx, rh, rt, eo1, ?_, ?_, ?_⟩
  · simpa [heo1] using hlp_ext
  · exact hrest_ext
  · exact hr1

private theorem nTbA2_extend (i0 i : List (Token × Locs)) (r : List TPT)
    (sfx : List (Token × Locs)) (eoA : Option (Locs × List HolChar))
    (ih : TypeMonoBelow .nTbase i0)
    (hA : PegEval cmlPEG (i0, nTbA2) (.success i r eoA)) :
    PegEval cmlPEG (i0 ++ sfx, nTbA2) (.success (i ++ sfx) r eoA) := by
  rw [nTbA2, pegEval_seqlCml_cons_some] at hA
  obtain ⟨i1, rh0, rt1, eo1, hlp, htail1, hr1⟩ := hA
  rw [pegEval_seqlCml_cons_some] at htail1
  obtain ⟨i2, rh2, rt2, eo2, hntl2, htail2, hr2⟩ := htail1
  rw [pegEval_seqlCml_cons_some] at htail2
  obtain ⟨i3, rhp, rt3, eo3, hrpar, htail3, hr3⟩ := htail2
  rw [pegEval_seqlCml_single] at htail3
  obtain ⟨i4, rn, eo4, hntyop, hi_i4, hrt3, heoA⟩ := htail3
  rw [pegEval_tokeq_success] at hlp
  obtain ⟨l0, rest0, hi0_eq, hi1_eq, hrhlp, heo1⟩ := hlp
  rw [pegEval_tokeq_success] at hrpar
  obtain ⟨l1, tailRpar, hi2_eq, hi3_eq, hrrp_eq, heo3⟩ := hrpar
  rw [heoA]
  have hntl2nt : PegEval cmlPEG (rest0, .nt (mkNT .nTypeList2) id)
      (.success i2 rh2 eo2) := by
    simpa [pnt, hi1_eq] using hntl2
  have hst_mem : ((Token.rparT, l1) :: tailRpar) ≠ [] →
      (holHd ((Token.rparT, l1) :: tailRpar)).1 ∈ stoppers .nTypeList2 := by
    intro _
    simpa [holHd] using rparT_mem_stoppers_nTypeList2
  have hst_ntl2 : i2 ≠ [] → (holHd i2).1 ∈ stoppers .nTypeList2 := by
    intro hne
    have hmem := hst_mem (by
      rw [← hi2_eq]
      exact hne)
    simpa [hi2_eq] using hmem
  have hstx_ntl2 : i2 = [] ∧ sfx ≠ [] →
      (holHd sfx).1 ∈ stoppers .nTypeList2 := by
    intro hh
    have hne : i2 ≠ [] := by
      rw [hi2_eq]
      simp
    exact absurd hh.1 hne
  have hrest0_lt : rest0.length < i0.length := by
    rw [hi0_eq]
    simp
  have hntl2ext := ih .nTypeList2 rest0 (typeMeasure_lt_of_lt hrest0_lt)
    (by simp [TypeMonoSet]) i2 rh2 sfx eo2 hst_ntl2 hstx_ntl2 hntl2nt
  have hlp_ext : PegEval cmlPEG (i0 ++ sfx, tokeq .lparT)
      (.success (rest0 ++ sfx) rh0 none) := by
    rw [hi0_eq, hrhlp]
    simp only [List.cons_append]
    rw [pegEval_tokeq_success]
    exact ⟨l0, rest0 ++ sfx, rfl, rfl, rfl, rfl⟩
  have hrpar_ext : PegEval cmlPEG (i2 ++ sfx, tokeq .rparT)
      (.success (i3 ++ sfx) rhp none) := by
    rw [hi2_eq, hi3_eq, hrrp_eq]
    simp only [List.cons_append]
    rw [pegEval_tokeq_success]
    exact ⟨l1, tailRpar ++ sfx, rfl, rfl, rfl, rfl⟩
  have hntyopnt : PegEval cmlPEG (i3, .nt (mkNT .nTyOp) id)
      (.success i4 rn eo4) := by
    simpa [pnt] using hntyop
  have hntyopext := nTyOp_input_monotone i3 i4 rn eo4 sfx hntyopnt
  have hntyopext' : PegEval cmlPEG (i3 ++ sfx, .nt (mkNT .nTyOp) id)
      (.success (i ++ sfx) rn eo4) := by
    simpa [hi_i4] using hntyopext
  have hrt3_eq : rt3 = rn := by simpa using hrt3
  have htail3_ext : PegEval cmlPEG (i3 ++ sfx,
      seqlCml [pnt .nTyOp] id) (.success (i ++ sfx) rt3 none) := by
    rw [hrt3_eq]
    exact (pegEval_seqlCml_single cmlPEG (pnt .nTyOp) id (i3 ++ sfx)
      (i ++ sfx) rn none).mpr
      ⟨i ++ sfx, rn, eo4, by simpa [pnt] using hntyopext', rfl, rfl, rfl⟩
  have hrt2_eq : rt2 = rhp ++ rt3 := by
    rw [hr3]
    simp
  have htail2_ext : PegEval cmlPEG (i2 ++ sfx,
      seqlCml [tokeq .rparT, pnt .nTyOp] id)
      (.success (i ++ sfx) rt2 none) := by
    rw [hrt2_eq]
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i3 ++ sfx, rhp, rt3, eo3, ?_, ?_, ?_⟩
    · simpa [heo3] using hrpar_ext
    · exact htail3_ext
    · simp
  have hrt1_eq : rt1 = rh2 ++ rt2 := by
    rw [hr2]
    simp
  have htail1_ext : PegEval cmlPEG (rest0 ++ sfx,
      seqlCml [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp] id)
      (.success (i ++ sfx) rt1 none) := by
    rw [hrt1_eq]
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i2 ++ sfx, rh2, rt2, eo2, ?_, ?_, ?_⟩
    · simpa [pnt] using hntl2ext
    · exact htail2_ext
    · simp
  rw [nTbA2, pegEval_seqlCml_cons_some]
  refine ⟨rest0 ++ sfx, rh0, rt1, eo1, ?_, ?_, ?_⟩
  · simpa [heo1] using hlp_ext
  · exact htail1_ext
  · exact hr1

private theorem nTbA3_extend (i0 i : List (Token × Locs)) (r : List TPT)
    (sfx : List (Token × Locs)) (eoA : Option (Locs × List HolChar))
    (hA : PegEval cmlPEG (i0, nTbA3) (.success i r eoA)) :
    PegEval cmlPEG (i0 ++ sfx, nTbA3) (.success (i ++ sfx) r eoA) := by
  rw [nTbA3, peg_eval_tok_SOME] at hA
  obtain ⟨tk, l, hP, hi0_eq, hr_eq, heoA⟩ := hA
  rw [nTbA3, peg_eval_tok_SOME]
  refine ⟨tk, l, hP, ?_, hr_eq, heoA⟩
  rw [hi0_eq]
  simp

private theorem nTbA4_extend (i0 i : List (Token × Locs)) (r : List TPT)
    (sfx : List (Token × Locs)) (eoA : Option (Locs × List HolChar))
    (hA : PegEval cmlPEG (i0, nTbA4) (.success i r eoA)) :
    PegEval cmlPEG (i0 ++ sfx, nTbA4) (.success (i ++ sfx) r eoA) := by
  rw [nTbA4] at hA
  rw [pegEval_pegfCml_cases] at hA
  obtain ⟨r0, h0, hc⟩ := hA
  rcases hc with ⟨fl, fe, hx, hx2⟩ | ⟨i', r', eo', hx, hx2⟩
  · cases hx2
    cases hx
  · simp only [PegResult.success.injEq] at hx2
    obtain ⟨hi_eq_i', hr_eq, heoA⟩ := hx2
    rw [hx] at h0
    have h0nt : PegEval cmlPEG (i0, .nt (mkNT .nTyOp) id)
        (.success i' r' eo') := by
      simpa [pnt] using h0
    have h0ext := nTyOp_input_monotone i0 i' r' eo' sfx h0nt
    have h0ext' : PegEval cmlPEG (i0 ++ sfx, .nt (mkNT .nTyOp) id)
        (.success (i ++ sfx) r' eo') := by
      simpa [hi_eq_i'] using h0ext
    rw [nTbA4, pegEval_pegfCml_cases]
    refine ⟨.success (i ++ sfx) r' eo', ?_,
      Or.inr ⟨i ++ sfx, r', eo', rfl, ?_⟩⟩
    · simpa [pnt] using h0ext'
    · rw [hr_eq, heoA]

private theorem nTbA2_nType_comma (i0 i : List (Token × Locs)) (r : List TPT)
    (eoA : Option (Locs × List HolChar))
    (hA : PegEval cmlPEG (i0, nTbA2) (.success i r eoA)) :
    ∃ l0 rest0 cl iComma rhType eoType,
      i0 = ((.lparT, l0) :: rest0) ∧
      PegEval cmlPEG (rest0, .nt (mkNT .nType) id)
        (.success ((.commaT, cl) :: iComma) rhType eoType) := by
  rw [nTbA2, pegEval_seqlCml_cons_some] at hA
  obtain ⟨i1, rh0, rt1, eo1, hlp, htail1, _⟩ := hA
  rw [pegEval_tokeq_success] at hlp
  obtain ⟨l0, rest0, hi0_eq, hi1_eq, _, _⟩ := hlp
  rw [pegEval_seqlCml_cons_some] at htail1
  obtain ⟨i2, rh2, rt2, eo2, hntl2, _, _⟩ := htail1
  have hntl2nt : PegEval cmlPEG (rest0, .nt (mkNT .nTypeList2) id)
      (.success i2 rh2 eo2) := by
    simpa [pnt, hi1_eq] using hntl2
  have hntl2rule := ntRuleEval cmlPEG_rules_nTypeList2 hntl2nt
  rw [nTypeList2Rule, pegEval_seqlCml_cons_some] at hntl2rule
  obtain ⟨j1, rhType, rtTail, eoT, hTypeRaw, hcommaTail, _⟩ := hntl2rule
  rw [pegEval_seqlCml_cons_some] at hcommaTail
  obtain ⟨j2, rcomma, rtail, eoComma, hcomma, _, _⟩ := hcommaTail
  rw [pegEval_tokeq_success] at hcomma
  obtain ⟨cl, iComma, hj1, _, _, _⟩ := hcomma
  have hType : PegEval cmlPEG (rest0, .nt (mkNT .nType) id)
      (.success ((.commaT, cl) :: iComma) rhType eoT) := by
    simpa [pnt, hj1] using hTypeRaw
  exact ⟨l0, rest0, cl, iComma, rhType, eoT, hi0_eq, hType⟩

private theorem choicel4_eo_eq (i0 i : List (Token × Locs)) (r : List TPT)
    (eo1 eo2 : Option (Locs × List HolChar))
    (h1 : PegEval cmlPEG (i0, choicelCml [nTbA1, nTbA2, nTbA3, nTbA4])
      (.success i r eo1))
    (h2 : PegEval cmlPEG (i0, choicelCml [nTbA1, nTbA2, nTbA3, nTbA4])
      (.success i r eo2)) :
    eo2 = eo1 := by
  have hdet := (peg_deterministic cmlPEG).1 i0
    (choicelCml [nTbA1, nTbA2, nTbA3, nTbA4]) (.success i r eo1) h1
  have hEq := (hdet (.success i r eo2)).mp h2
  simp only [PegResult.success.injEq] at hEq
  exact hEq.2.2

private theorem typeMono_nTbase (i0 : List (Token × Locs))
    (ih : TypeMonoBelow .nTbase i0) : TypeMonoAt .nTbase i0 := by
  intro _hmem i r sfx eo _hst _hstx h
  have hpe := ntRuleEval cmlPEG_rules_nTbase h
  rw [nTbaseRule_eq] at hpe
  obtain ⟨a, ha, eoA, hA⟩ :=
    pegEval_choicelCml_success_same cmlPEG _ _ _ _ _ hpe
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · have hAext := nTbA1_extend i0 i r sfx eoA ih hA
    have horig := choicel_first cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
      i0 i r eoA hA
    have hext := choicel_first cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
      (i0 ++ sfx) (i ++ sfx) r eoA hAext
    have heq_eo := choicel4_eo_eq i0 i r eo eoA hpe horig
    apply ntEvalOfRule cmlPEG_rules_nTbase
    rw [nTbaseRule_eq]
    rw [← heq_eo]
    exact hext
  · have hAext := nTbA2_extend i0 i r sfx eoA ih hA
    obtain ⟨l0, rest0, cl, iComma, rhType, eoType, hi0, hType⟩ :=
      nTbA2_nType_comma i0 i r eoA hA
    have hst_type : ((Token.commaT, cl) :: iComma) ≠ [] →
        (holHd ((Token.commaT, cl) :: iComma)).1 ∈ stoppers .nType := by
      intro _
      simpa [holHd] using commaT_mem_stoppers_nType
    have hstx_type : ((Token.commaT, cl) :: iComma) = [] ∧ sfx ≠ [] →
        (holHd sfx).1 ∈ stoppers .nType := by
      intro hh
      exact absurd hh.1 (by simp)
    have hrest0_lt : rest0.length < i0.length := by
      rw [hi0]
      simp
    have hTypeExt := ih .nType rest0 (typeMeasure_lt_of_lt hrest0_lt)
      (by simp [TypeMonoSet]) ((Token.commaT, cl) :: iComma) rhType sfx eoType
      hst_type hstx_type hType
    have hfA1 : PegEval cmlPEG (i0, nTbA1) (.failure cl cmlPEG.tokFalse) := by
      rw [hi0]
      exact nTbA1_fail_of_nType_comma l0 rest0 cl iComma rhType eoType hType
    have hfA1ext : PegEval cmlPEG (i0 ++ sfx, nTbA1) (.failure cl cmlPEG.tokFalse) := by
      rw [hi0]
      simp only [List.cons_append]
      exact nTbA1_fail_of_nType_comma l0 (rest0 ++ sfx) cl (iComma ++ sfx)
        rhType eoType hTypeExt
    have htail_orig := choicel_first cmlPEG nTbA2 [nTbA3, nTbA4]
      i0 i r eoA hA
    have horig := choicel_second cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
      i0 i r eoA cl cmlPEG.tokFalse hfA1 htail_orig
    have htail_ext := choicel_first cmlPEG nTbA2 [nTbA3, nTbA4]
      (i0 ++ sfx) (i ++ sfx) r eoA hAext
    have hext := choicel_second cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
      (i0 ++ sfx) (i ++ sfx) r eoA cl cmlPEG.tokFalse hfA1ext htail_ext
    have heq_eo := choicel4_eo_eq i0 i r eo
      (optmax maxErr (some (cl, cmlPEG.tokFalse)) eoA) hpe horig
    apply ntEvalOfRule cmlPEG_rules_nTbase
    rw [nTbaseRule_eq]
    rw [← heq_eo]
    exact hext
  · have hAext := nTbA3_extend i0 i r sfx eoA hA
    have hA0 := hA
    rw [nTbA3, peg_eval_tok_SOME] at hA0
    obtain ⟨tk, l, hP, hi0, _, _⟩ := hA0
    have hne_lpar : tk ≠ .lparT := by
      intro heq
      rw [heq] at hP
      simp [isTyvarT] at hP
    have hfA1 : PegEval cmlPEG (i0, nTbA1) (.failure l cmlPEG.tokFalse) := by
      rw [hi0]
      simpa [nTbA1] using
        seqlCml_tok_fail_of_head .lparT [pnt .nType, tokeq .rparT]
          (bindNT .nTbase) (tk, l) i hne_lpar
    have hfA2 : PegEval cmlPEG (i0, nTbA2) (.failure l cmlPEG.tokFalse) := by
      rw [hi0]
      simpa [nTbA2] using
        seqlCml_tok_fail_of_head .lparT
          [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
          (bindNT .nTbase) (tk, l) i hne_lpar
    have hfA1ext : PegEval cmlPEG (i0 ++ sfx, nTbA1) (.failure l cmlPEG.tokFalse) := by
      rw [hi0]
      simp only [List.cons_append]
      simpa [nTbA1] using
        seqlCml_tok_fail_of_head .lparT [pnt .nType, tokeq .rparT]
          (bindNT .nTbase) (tk, l) (i ++ sfx) hne_lpar
    have hfA2ext : PegEval cmlPEG (i0 ++ sfx, nTbA2) (.failure l cmlPEG.tokFalse) := by
      rw [hi0]
      simp only [List.cons_append]
      simpa [nTbA2] using
        seqlCml_tok_fail_of_head .lparT
          [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
          (bindNT .nTbase) (tk, l) (i ++ sfx) hne_lpar
    have t2o := choicel_first cmlPEG nTbA3 [nTbA4] i0 i r eoA hA
    have t1o := choicel_second cmlPEG nTbA2 [nTbA3, nTbA4]
      i0 i r eoA l cmlPEG.tokFalse hfA2 t2o
    have horig := choicel_second cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
      i0 i r (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA)
      l cmlPEG.tokFalse hfA1 t1o
    have t2e := choicel_first cmlPEG nTbA3 [nTbA4]
      (i0 ++ sfx) (i ++ sfx) r eoA hAext
    have t1e := choicel_second cmlPEG nTbA2 [nTbA3, nTbA4]
      (i0 ++ sfx) (i ++ sfx) r eoA l cmlPEG.tokFalse hfA2ext t2e
    have hext := choicel_second cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
      (i0 ++ sfx) (i ++ sfx) r (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA)
      l cmlPEG.tokFalse hfA1ext t1e
    have heq_eo := choicel4_eo_eq i0 i r eo
      (optmax maxErr (some (l, cmlPEG.tokFalse))
        (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA)) hpe horig
    apply ntEvalOfRule cmlPEG_rules_nTbase
    rw [nTbaseRule_eq]
    rw [← heq_eo]
    exact hext
  · have hAext := nTbA4_extend i0 i r sfx eoA hA
    have hA0 := hA
    rw [nTbA4] at hA0
    rw [pegEval_pegfCml_cases] at hA0
    obtain ⟨r0, h0, hc⟩ := hA0
    rcases hc with ⟨fl, fe, hx, hx2⟩ | ⟨i', r', eo', hx, hx2⟩
    · cases hx2
      cases hx
    · simp only [PegResult.success.injEq] at hx2
      obtain ⟨_, _, _⟩ := hx2
      rw [hx] at h0
      have h0nt : PegEval cmlPEG (i0, .nt (mkNT .nTyOp) id)
          (.success i' r' eo') := by
        simpa [pnt] using h0
      obtain ⟨tk, l, rest, hi0, hne_lpar, hnty⟩ :=
        ntTyOp_head_facts i0 i' r' eo' h0nt
      have hfA1 : PegEval cmlPEG (i0, nTbA1) (.failure l cmlPEG.tokFalse) := by
        rw [hi0]
        simpa [nTbA1] using
          seqlCml_tok_fail_of_head .lparT [pnt .nType, tokeq .rparT]
            (bindNT .nTbase) (tk, l) rest hne_lpar
      have hfA2 : PegEval cmlPEG (i0, nTbA2) (.failure l cmlPEG.tokFalse) := by
        rw [hi0]
        simpa [nTbA2] using
          seqlCml_tok_fail_of_head .lparT
            [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
            (bindNT .nTbase) (tk, l) rest hne_lpar
      have hfA3 : PegEval cmlPEG (i0, nTbA3) (.failure l cmlPEG.tokFalse) := by
        rw [hi0]
        exact nTbA3_fail (tk, l) rest hnty
      have hfA1ext : PegEval cmlPEG (i0 ++ sfx, nTbA1) (.failure l cmlPEG.tokFalse) := by
        rw [hi0]
        simp only [List.cons_append]
        simpa [nTbA1] using
          seqlCml_tok_fail_of_head .lparT [pnt .nType, tokeq .rparT]
            (bindNT .nTbase) (tk, l) (rest ++ sfx) hne_lpar
      have hfA2ext : PegEval cmlPEG (i0 ++ sfx, nTbA2) (.failure l cmlPEG.tokFalse) := by
        rw [hi0]
        simp only [List.cons_append]
        simpa [nTbA2] using
          seqlCml_tok_fail_of_head .lparT
            [pnt .nTypeList2, tokeq .rparT, pnt .nTyOp]
            (bindNT .nTbase) (tk, l) (rest ++ sfx) hne_lpar
      have hfA3ext : PegEval cmlPEG (i0 ++ sfx, nTbA3) (.failure l cmlPEG.tokFalse) := by
        rw [hi0]
        simp only [List.cons_append]
        exact nTbA3_fail (tk, l) (rest ++ sfx) hnty
      have t3o := choicel_first cmlPEG nTbA4 [] i0 i r eoA hA
      have t2o := choicel_second cmlPEG nTbA3 [nTbA4]
        i0 i r eoA l cmlPEG.tokFalse hfA3 t3o
      have t1o := choicel_second cmlPEG nTbA2 [nTbA3, nTbA4]
        i0 i r (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA)
        l cmlPEG.tokFalse hfA2 t2o
      have horig := choicel_second cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
        i0 i r
        (optmax maxErr (some (l, cmlPEG.tokFalse))
          (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA))
        l cmlPEG.tokFalse hfA1 t1o
      have t3e := choicel_first cmlPEG nTbA4 []
        (i0 ++ sfx) (i ++ sfx) r eoA hAext
      have t2e := choicel_second cmlPEG nTbA3 [nTbA4]
        (i0 ++ sfx) (i ++ sfx) r eoA l cmlPEG.tokFalse hfA3ext t3e
      have t1e := choicel_second cmlPEG nTbA2 [nTbA3, nTbA4]
        (i0 ++ sfx) (i ++ sfx) r
        (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA)
        l cmlPEG.tokFalse hfA2ext t2e
      have hext := choicel_second cmlPEG nTbA1 [nTbA2, nTbA3, nTbA4]
        (i0 ++ sfx) (i ++ sfx) r
        (optmax maxErr (some (l, cmlPEG.tokFalse))
          (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA))
        l cmlPEG.tokFalse hfA1ext t1e
      have heq_eo := choicel4_eo_eq i0 i r eo
        (optmax maxErr (some (l, cmlPEG.tokFalse))
          (optmax maxErr (some (l, cmlPEG.tokFalse))
            (optmax maxErr (some (l, cmlPEG.tokFalse)) eoA))) hpe horig
      apply ntEvalOfRule cmlPEG_rules_nTbase
      rw [nTbaseRule_eq]
      rw [← heq_eo]
      exact hext

/-- Original `Type_input_monotone` (`pegCompleteScript.sml:1139`): a
    successful parse of a type nonterminal survives appending to the rest of
    the input when the parse's tail starts with a stop token.

    Length note: HOL's proof is about 176 lines; the Lean proof and its
    per-nonterminal cases are about four times longer because the rule-table
    lookups, ordered-choice error bookkeeping and token-discrimination cases
    that HOL discharges with `simp`/`gvs` are explicit. -/
@[hol "cakeml/compiler/parsing/proofs/pegCompleteScript.sml" "Type_input_monotone"]
theorem type_input_monotone
    (N : Nonterminal) (i0 i : List (Token × Locs))
    (r : List (Flapjack.Misc.Grammar.ParseTree Token Nonterminal Locs))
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
  exact key (i0.length * 100 + ntRank (mkNT N)) i0 N le_rfl hmem' i r sfx eo hst hstx hpe

end Flapjack.CakeParser
