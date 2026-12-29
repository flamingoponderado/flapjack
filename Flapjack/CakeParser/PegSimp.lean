module

public import Flapjack.CakeParser.PegSimpAttr
public import Flapjack.CakeParser.PegCmlRules
public import Flapjack.CakeParser.PegWrongTok
public import Flapjack.CakeParser.PegComplete
public import Flapjack.CakeParser.CmlNTProps

@[expose] public section

/-! Shared `peg_step` simp set and tactic macros for the `pegComplete` proofs.

HOL's `simp[peg_eval_NT_SOME, cmlpeg_rules_applied, seql_cons_SOME, seql_cons,
choicel_cons, peg_eval_tok, peg_eval_tok_SOME, peg_eval_rpt,
peg_eval_seqempty]` is replaced here by specialized success/failure
characterisations of every `cmlPEG` expression shape, plus the rule-table
lookups in `PegCmlRules`.  The lemmas are Flapjack infrastructure, with no HOL
declaration. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-! ## Basic packet results -/

@[peg_step] theorem peg_success_inj {α γ ε : Type} (i i' : List (α × Locs))
    (r r' : γ) (eo eo' : Option (Locs × ε)) :
    ((PegResult.success i r eo : PegResult (List (α × Locs)) γ ε) =
        .success i' r' eo') ↔ i = i' ∧ r = r' ∧ eo = eo' := by
  constructor
  · intro h
    injection h with hi hr heo
    exact ⟨hi, hr, heo⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

@[peg_step] theorem peg_failure_inj {α γ ε : Type} (fl fl' : Locs) (fe fe' : ε) :
    ((PegResult.failure fl fe : PegResult α γ ε) = .failure fl' fe') ↔
      fl = fl' ∧ fe = fe' := by
  constructor
  · intro h
    injection h with hfl hfe
    exact ⟨hfl, hfe⟩
  · rintro ⟨rfl, rfl⟩
    rfl

@[peg_step] theorem peg_success_ne_failure {α γ ε : Type}
    (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) (fl : Locs) (fe : ε) :
    ((PegResult.success i r eo : PegResult (List (α × Locs)) γ ε) =
      .failure fl fe) ↔ False := by
  simp

@[peg_step] theorem peg_failure_ne_success {α γ ε : Type}
    (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)) (fl : Locs) (fe : ε) :
    ((PegResult.failure fl fe : PegResult (List (α × Locs)) γ ε) =
      .success i r eo) ↔ False := by
  simp

@[peg_step] theorem peg_some_inj_rev {α : Type} (a b : α) :
    (some a = some b) ↔ b = a := by
  constructor
  · intro h
    injection h with hab
    exact hab.symm
  · intro h
    rw [h]

/-! ## Nonterminal, sequence, choice, try, repetition, token steps -/

@[peg_nt] theorem peg_nt_success_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 i : List (α × Locs)) (N : Sum β Nat) (r : γ)
    (eo : Option (Locs × ε)) :
    PegEval G (i0, .nt N id) (.success i r eo) ↔
      ∃ rule, G.rules.lookup N = some rule ∧
        PegEval G (i0, rule) (.success i r eo) := by
  rw [peg_eval_NT_SOME]
  constructor
  · rintro ⟨r0, rule, hr, hlook, hpe⟩
    have hr' : r = r0 := by simpa using hr
    exact ⟨rule, hlook, by simpa [hr'] using hpe⟩
  · rintro ⟨rule, hlook, hpe⟩
    exact ⟨r, rule, rfl, hlook, hpe⟩

@[peg_nt] theorem peg_nt_failure_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 : List (α × Locs)) (N : Sum β Nat) (fl : Locs) (fe : ε) :
    PegEval G (i0, .nt N id) (.failure fl fe) ↔
      ∃ rule, G.rules.lookup N = some rule ∧
        PegEval G (i0, rule) (.failure fl fe) := by
  rw [peg_eval_NT]
  constructor
  · rintro ⟨r0, hr, rule, hlook, hpe⟩
    cases r0 with
    | failure fl' fe' =>
      simp only [resultmap] at hr
      injection hr with hfl hfe
      subst hfl
      subst hfe
      exact ⟨rule, hlook, hpe⟩
    | success i r eo =>
      simp only [resultmap] at hr
      cases hr
  · rintro ⟨rule, hlook, hpe⟩
    exact ⟨.failure fl fe, rfl, rule, hlook, hpe⟩

@[peg_step] theorem peg_seql_cons_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (f : List δ → List δ) (fl : Locs) (fe : ε) :
    PegEval G (i0, seqlCml (h :: t) f) (.failure fl fe) ↔
      PegEval G (i0, h) (.failure fl fe) ∨
        ∃ i1 rh eo1, PegEval G (i0, h) (.success i1 rh eo1) ∧
          PegEval G (i1, seqlCml t id) (.failure fl fe) := by
  rw [pegEval_seqlCml_cons (.failure fl fe) G i0 h t f]
  constructor
  · rintro (⟨fl', fe', h1, hx⟩ | ⟨rh, i1, fl', fe', eopt, h1, h2, hx⟩ |
      ⟨rh, i1, i, rt, eopt1, eopt2, h1, h2, hx⟩)
    · simp only [peg_failure_inj] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact Or.inl h1
    · simp only [peg_failure_inj] at hx
      obtain ⟨rfl, rfl⟩ := hx
      exact Or.inr ⟨i1, rh, eopt, h1, h2⟩
    · simp only [peg_failure_ne_success] at hx
  · rintro (h1 | ⟨i1, rh, eopt, h1, h2⟩)
    · exact Or.inl ⟨fl, fe, h1, rfl⟩
    · exact Or.inr (Or.inl ⟨rh, i1, fl, fe, eopt, h1, h2, rfl⟩)

@[peg_step] theorem peg_seql_nil_success_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 i : List (α × Locs))
    (r : List δ) (eo : Option (Locs × ε)) (f : List δ → List δ) :
    PegEval G (i0, seqlCml [] f) (.success i r eo) ↔
      i = i0 ∧ r = f [] ∧ eo = none :=
  pegEval_seqlCml_nil G i0 i r eo f

@[peg_step] theorem peg_seql_nil_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (f : List δ → List δ) (fl : Locs) (fe : ε) :
    PegEval G (i0, seqlCml ([] : List (PegSym α β (List δ) ε)) f)
      (.failure fl fe) ↔ False := by
  rw [seqlCml_eq_rawSeql]
  simp only [rawSeql, List.foldr_nil]
  rw [pegfCml, peg_eval_seq_NONE]
  constructor
  · rintro (h1 | ⟨i, r, eo, h1, hempty⟩)
    · rw [peg_eval_empty] at h1
      cases h1
    · rw [peg_eval_empty] at hempty
      cases hempty
  · intro h
    cases h

theorem peg_seql_single_success_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (s : PegSym α β (List δ) ε)
    (f : List δ → List δ) (i0 i : List (α × Locs))
    (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, seqlCml [s] f) (.success i r eo) ↔
      ∃ i1 rh eo1, PegEval G (i0, s) (.success i1 rh eo1) ∧
        i = i1 ∧ r = f rh ∧ eo = none :=
  pegEval_seqlCml_single G s f i0 i r eo

theorem peg_seql_single_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (s : PegSym α β (List δ) ε)
    (f : List δ → List δ) (i0 : List (α × Locs))
    (fl : Locs) (fe : ε) :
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
    exact Or.inl ((peg_eval_seq_NONE G i0 s (.empty []) (· ++ ·) fl fe).mpr
      (Or.inl h))

@[peg_step] theorem peg_choicel_cons_success_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (i : List (α × Locs)) (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, choicelCml (h :: t)) (.success i r eo) ↔
      PegEval G (i0, h) (.success i r eo) ∨
        ∃ eo2 fl1 fe1,
          PegEval G (i0, h) (.failure fl1 fe1) ∧
          PegEval G (i0, choicelCml t) (.success i r eo2) ∧
          eo = optmax maxErr (some (fl1, fe1)) eo2 := by
  rw [pegEval_choicelCml_cons]
  constructor
  · rintro ⟨r0, hr0, hc⟩
    rcases hc with ⟨i', ptl, eo', rfl, hx⟩ |
      ⟨res2, fl1, fe1, i', ptl, eopt, fl2, fe2, rfl, hres, hc2⟩
    · simp only [peg_success_inj] at hx
      obtain ⟨hi, hr, heo⟩ := hx
      refine Or.inl ?_
      have hr0' : PegEval G (i0, h) (.success i r eo') := by
        simpa [hi, hr] using hr0
      simpa [heo] using hr0'
    · rcases hc2 with ⟨rfl, hx⟩ | ⟨rfl, hx⟩
      · simp only [peg_success_inj] at hx
        obtain ⟨hi, hr, heo⟩ := hx
        refine Or.inr ⟨eopt, fl1, fe1, ?_, ?_, ?_⟩
        · simpa [hi, hr] using hr0
        · simpa [hi, hr] using hres
        · exact heo
      · simp only [peg_success_ne_failure] at hx
  · rintro (h1 | ⟨eo2, fl1, fe1, hf, hres, rfl⟩)
    · exact ⟨.success i r eo, h1, Or.inl ⟨i, r, eo, rfl, rfl⟩⟩
    · exact ⟨.failure fl1 fe1, hf,
        Or.inr ⟨.success i r eo2, fl1, fe1, i, r, eo2, eof, G.tokEof,
          rfl, hres, Or.inl ⟨rfl, rfl⟩⟩⟩

@[peg_step] theorem peg_choicel_cons_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (fl : Locs) (fe : ε) :
    PegEval G (i0, choicelCml (h :: t)) (.failure fl fe) ↔
      ∃ fl1 fe1 fl2 fe2,
        PegEval G (i0, h) (.failure fl1 fe1) ∧
        PegEval G (i0, choicelCml t) (.failure fl2 fe2) ∧
        (fl, fe) = maxErr (fl1, fe1) (fl2, fe2) := by
  rw [pegEval_choicelCml_cons_fail]
  constructor
  · rintro ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩
    refine ⟨fl1, fe1, fl2, fe2, h1, h2, ?_⟩
    simp only [peg_failure_inj] at hx
    exact Prod.ext hx.1 hx.2
  · rintro ⟨fl1, fe1, fl2, fe2, h1, h2, hx⟩
    refine ⟨fl1, fe1, fl2, fe2, h1, h2, ?_⟩
    rw [Prod.ext_iff] at hx
    obtain ⟨hfl, hfe⟩ := hx
    have hgl : fl = (maxErr (fl1, fe1) (fl2, fe2)).1 := hfl
    have gfe : fe = (maxErr (fl1, fe1) (fl2, fe2)).2 := hfe
    rw [hgl, gfe]

@[peg_step] theorem peg_choicel_nil_success_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 i : List (α × Locs))
    (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, choicelCml ([] : List (PegSym α β (List δ) ε)))
      (.success i r eo) ↔ False := by
  rw [pegEvalChoicelNil]
  simp

@[peg_step] theorem peg_choicel_nil_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs)) (fl : Locs) (fe : ε) :
    PegEval G (i0, choicelCml ([] : List (PegSym α β (List δ) ε)))
      (.failure fl fe) ↔ fl = sloc i0 ∧ fe = G.notFail := by
  rw [pegEvalChoicelNil]
  constructor
  · intro h
    simp only [peg_failure_inj] at h
    exact h
  · rintro ⟨rfl, rfl⟩
    rfl

@[peg_step] theorem peg_try_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (s : PegSym α β (List δ) ε) (fl : Locs) (fe : ε) :
    PegEval G (i0, tryCml s) (.failure fl fe) ↔ False := by
  rw [pegEval_try]
  constructor
  · rintro (⟨fl', fe', h1, hx⟩ | ⟨i, r, eo, h1, hx⟩)
    · simp only [peg_failure_ne_success] at hx
    · simp only [peg_failure_ne_success] at hx
  · intro h
    cases h

@[peg_step] theorem peg_try_success_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (s : PegSym α β (List δ) ε) (i : List (α × Locs))
    (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, tryCml s) (.success i r eo) ↔
      (∃ fl fe, PegEval G (i0, s) (.failure fl fe) ∧
        i = i0 ∧ r = [] ∧ eo = optmax maxErr (some (fl, fe)) none) ∨
      ∃ i1 r1 eo1, PegEval G (i0, s) (.success i1 r1 eo1) ∧
        i = i1 ∧ r = r1 ∧ eo = eo1 := by
  rw [pegEval_try]
  constructor
  · rintro (⟨fl, fe, h1, hx⟩ | ⟨i1, r1, eo1, h1, hx⟩)
    · simp only [peg_success_inj] at hx
      obtain ⟨hi, hr, heo⟩ := hx
      exact Or.inl ⟨fl, fe, h1, hi, hr, heo⟩
    · simp only [peg_success_inj] at hx
      obtain ⟨hi, hr, heo⟩ := hx
      exact Or.inr ⟨i1, r1, eo1, h1, hi, hr, heo⟩
  · rintro (⟨fl, fe, h1, hi, hr, heo⟩ |
      ⟨i1, r1, eo1, h1, hi, hr, heo⟩)
    · refine Or.inl ⟨fl, fe, h1, ?_⟩
      rw [hi, hr, heo]
    · refine Or.inr ⟨i1, r1, eo1, h1, ?_⟩
      rw [hi, hr, heo]

@[peg_step] theorem peg_rpt_failure_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 : List (α × Locs)) (s : PegSym α β γ ε) (f : List γ → γ)
    (fl : Locs) (fe : ε) :
    PegEval G (i0, .rpt s f) (.failure fl fe) ↔ False := by
  rw [peg_eval_rpt]
  constructor
  · rintro ⟨i, l, err, h1, hx⟩
    simp only [peg_failure_ne_success] at hx
  · intro h
    cases h

@[peg_step] theorem peg_rpt_success_iff {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 i : List (α × Locs)) (s : PegSym α β γ ε) (f : List γ → γ)
    (r : γ) (eo : Option (Locs × ε)) :
    PegEval G (i0, .rpt s f) (.success i r eo) ↔
      ∃ l err, PegEvalList G (i0, s) (i, l, err) ∧
        r = f l ∧ eo = some err := by
  rw [peg_eval_rpt]
  constructor
  · rintro ⟨i', l, err, hlist, hx⟩
    simp only [peg_success_inj] at hx
    obtain ⟨hi, hr, heo⟩ := hx
    rw [← hi] at hlist
    exact ⟨l, err, hlist, hr, heo⟩
  · rintro ⟨l, err, hlist, hr, heo⟩
    refine ⟨i, l, err, hlist, ?_⟩
    rw [hr, heo]

@[peg_step] theorem peg_pegf_failure_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 : List (α × Locs))
    (s : PegSym α β (List δ) ε) (f : List δ → List δ)
    (fl : Locs) (fe : ε) :
    PegEval G (i0, pegfCml s f) (.failure fl fe) ↔
      PegEval G (i0, s) (.failure fl fe) := by
  simp only [pegfCml]
  rw [peg_eval_seq_NONE]
  constructor
  · rintro (h1 | ⟨i, r, eo, h1, hempty⟩)
    · exact h1
    · rw [peg_eval_empty] at hempty
      cases hempty
  · intro h
    exact Or.inl h

@[peg_step] theorem peg_pegf_success_iff {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (i0 i : List (α × Locs))
    (s : PegSym α β (List δ) ε) (f : List δ → List δ)
    (r : List δ) (eo : Option (Locs × ε)) :
    PegEval G (i0, pegfCml s f) (.success i r eo) ↔
      ∃ r0 eo0, PegEval G (i0, s) (.success i r0 eo0) ∧
        r = f r0 ∧ eo = none := by
  rw [pegEval_pegfCml_cases]
  constructor
  · rintro ⟨r0, h0, hc⟩
    rcases hc with ⟨fl, fe, hx, hx2⟩ | ⟨i', r', eo', hx, hx2⟩
    · rw [hx] at hx2
      simp only [peg_success_ne_failure] at hx2
    · simp only [peg_success_inj] at hx2
      obtain ⟨hi, hr, heo⟩ := hx2
      rw [hx] at h0
      rw [← hi] at h0
      exact ⟨r', eo', h0, hr, heo⟩
  · rintro ⟨r0, eo0, h0, hr, heo⟩
    refine ⟨.success i r0 eo0, h0, Or.inr ⟨i, r0, eo0, rfl, ?_⟩⟩
    rw [hr, heo]

@[peg_step] theorem peg_pnt_eq {α β ε : Type} (n : Nonterminal) :
    (pnt (α := α) (β := β) (ε := ε) n) = .nt (mkNT n) id := rfl

/-! ## Existing characterisation theorems registered directly -/

attribute [peg_step] pegEval_seqlCml_cons_some
attribute [peg_step] peg_eval_seq_SOME peg_eval_seq_NONE
attribute [peg_step] pegEval_tokeq_success
attribute [peg_step] pegEval_tokeq_failure
attribute [peg_step] peg_eval_tok_SOME
attribute [peg_step] peg_eval_tok_NONE
attribute [peg_step] exists_eq_left exists_eq_right exists_eq_left' exists_eq_right'
attribute [peg_step] and_true true_and and_assoc and_self

@[peg_step] theorem peg_id_eq {α : Type} (a : α) : id a = a := rfl

/-! ## Nonterminal lookup extraction and determinism helpers -/

theorem peg_nt_rule_eval {n : Nonterminal} {rule : CmlRule}
    {i0 i : List (Token × Locs)} {r : List CmlPT}
    {eo : Option (Locs × List HolChar)}
    (hlook : cmlPEG.rules.lookup (mkNT n) = some rule)
    (h : PegEval cmlPEG (i0, .nt (mkNT n) id) (.success i r eo)) :
    PegEval cmlPEG (i0, rule) (.success i r eo) := by
  simp only [peg_nt] at h
  obtain ⟨rule', hlook', hpe⟩ := h
  rw [hlook] at hlook'
  obtain rfl := Option.some.inj hlook'
  exact hpe

theorem peg_nt_of_rule {n : Nonterminal} {rule : CmlRule}
    {i0 i : List (Token × Locs)} {r : List CmlPT}
    {eo : Option (Locs × List HolChar)}
    (hlook : cmlPEG.rules.lookup (mkNT n) = some rule)
    (h : PegEval cmlPEG (i0, rule) (.success i r eo)) :
    PegEval cmlPEG (i0, .nt (mkNT n) id) (.success i r eo) := by
  simp only [peg_nt]
  exact ⟨rule, hlook, h⟩

theorem peg_seql_cons_success {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (f : List δ → List δ) {i0 i1 : List (α × Locs)} {rh rt : List δ}
    {eo1 eo : Option (Locs × ε)} {i : List (α × Locs)}
    (h1 : PegEval G (i0, h) (.success i1 rh eo1))
    (h2 : PegEval G (i1, seqlCml t id) (.success i rt eo)) :
    PegEval G (i0, seqlCml (h :: t) f) (.success i (f (rh ++ rt)) eo) :=
  (pegEval_seqlCml_cons_some G i0 h t f i (f (rh ++ rt)) eo).mpr
    ⟨i1, rh, rt, eo1, h1, h2, rfl⟩

theorem peg_seql_single_success {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) (f : List δ → List δ)
    {i0 i : List (α × Locs)} {r : List δ} {eo : Option (Locs × ε)}
    (h : PegEval G (i0, s) (.success i r eo)) :
    PegEval G (i0, seqlCml [s] f) (.success i (f r) none) :=
  (pegEval_seqlCml_single G s f i0 i (f r) none).mpr ⟨i, r, eo, h, rfl, rfl, rfl⟩

theorem peg_seql_cons_failure_of_tail {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (f : List δ → List δ) {i0 i1 : List (α × Locs)} {rh : List δ}
    {eo1 : Option (Locs × ε)} {fl : Locs} {fe : ε}
    (h1 : PegEval G (i0, h) (.success i1 rh eo1))
    (h2 : PegEval G (i1, seqlCml t id) (.failure fl fe)) :
    PegEval G (i0, seqlCml (h :: t) f) (.failure fl fe) :=
  (peg_seql_cons_failure_iff G i0 h t f fl fe).mpr
    (Or.inr ⟨i1, rh, eo1, h1, h2⟩)

theorem peg_seql_cons_failure_of_head {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (h : PegSym α β (List δ) ε) (t : List (PegSym α β (List δ) ε))
    (f : List δ → List δ) {i0 : List (α × Locs)} {fl : Locs} {fe : ε}
    (hf : PegEval G (i0, h) (.failure fl fe)) :
    PegEval G (i0, seqlCml (h :: t) f) (.failure fl fe) :=
  (peg_seql_cons_failure_iff G i0 h t f fl fe).mpr (Or.inl hf)

theorem peg_seql_single_failure {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) (f : List δ → List δ)
    {i0 : List (α × Locs)} {fl : Locs} {fe : ε}
    (h : PegEval G (i0, s) (.failure fl fe)) :
    PegEval G (i0, seqlCml [s] f) (.failure fl fe) :=
  (peg_seql_single_failure_iff G s f i0 fl fe).mpr h

theorem peg_rpt_success_of_list {α β γ ε : Type} (G : Peg α β γ ε)
    (s : PegSym α β γ ε) (f : List γ → γ) {i0 i : List (α × Locs)}
    {l : List γ} {err : Locs × ε}
    (h : PegEvalList G (i0, s) (i, l, err)) :
    PegEval G (i0, .rpt s f) (.success i (f l) (some err)) :=
  (peg_eval_rpt G i0 s f (.success i (f l) (some err))).mpr ⟨i, l, err, h, rfl⟩

theorem peg_try_success_of_fail {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) {i0 : List (α × Locs)} {fl : Locs} {fe : ε}
    (h : PegEval G (i0, s) (.failure fl fe)) :
    PegEval G (i0, tryCml s) (.success i0 [] (some (fl, fe))) := by
  rw [peg_try_success_iff]
  refine Or.inl ⟨fl, fe, h, rfl, rfl, ?_⟩
  rfl

theorem peg_try_success_of_success {α β δ ε : Type} (G : Peg α β (List δ) ε)
    (s : PegSym α β (List δ) ε) {i0 i : List (α × Locs)} {r : List δ}
    {eo : Option (Locs × ε)}
    (h : PegEval G (i0, s) (.success i r eo)) :
    PegEval G (i0, tryCml s) (.success i r eo) := by
  rw [peg_try_success_iff]
  exact Or.inr ⟨i, r, eo, h, rfl, rfl, rfl⟩

theorem pegEval_tokeq_failure_ne {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (t : Token) {tk : Token} {l : Locs} {rest : List (Token × Locs)}
    (hne : tk ≠ t) :
    PegEval G ((tk, l) :: rest, tokeq t) (.failure l G.tokFalse) := by
  rw [pegEval_tokeq_failure]
  exact Or.inl ⟨(tk, l), rest, rfl, hne, rfl, rfl⟩

theorem pegEval_tokeq_failure_nil {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (t : Token) :
    PegEval G ([], tokeq t) (.failure eof G.tokEof) := by
  rw [pegEval_tokeq_failure]
  exact Or.inr ⟨rfl, rfl, rfl⟩

theorem pegEval_tokeq_self {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    (t : Token) (l : Locs) (rest : List (Token × Locs)) :
    PegEval G ((t, l) :: rest, tokeq t)
      (.success rest (mktokLf (t, l)) none) :=
  (pegEval_tokeq_success G t ((t, l) :: rest) rest (mktokLf (t, l)) none).mpr
    ⟨l, rest, rfl, rfl, rfl, rfl⟩

theorem peg_tok_failure_of_false {α β γ ε : Type} (G : Peg α β γ ε)
    {tk : α} {l : Locs} {rest : List (α × Locs)} {P : α → Bool}
    {f : α × Locs → γ} (hP : P tk = false) :
    PegEval G ((tk, l) :: rest, .tok P f) (.failure l G.tokFalse) := by
  rw [peg_eval_tok_NONE]
  exact Or.inl ⟨(tk, l), rest, rfl, rfl, rfl, hP⟩

theorem peg_tokeq_fail_of_stopper {N : Nonterminal} {t : Token}
    (i sfx : List (Token × Locs))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers N)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (ht : t ∉ stoppers N) :
    ∃ fl fe, PegEval cmlPEG (i ++ sfx, tokeq t) (.failure fl fe) := by
  cases i with
  | nil =>
    cases sfx with
    | nil => exact ⟨eof, cmlPEG.tokEof, pegEval_tokeq_failure_nil cmlPEG t⟩
    | cons hd tl =>
      obtain ⟨tk, l⟩ := hd
      have hmem : tk ∈ stoppers N := by
        simpa [holHd] using hstx ⟨rfl, by simp⟩
      have hne : tk ≠ t := by
        intro heq
        rw [heq] at hmem
        exact ht hmem
      exact ⟨l, cmlPEG.tokFalse, pegEval_tokeq_failure_ne cmlPEG t hne⟩
  | cons hd tl =>
    obtain ⟨tk, l⟩ := hd
    have hmem : tk ∈ stoppers N := by
      simpa [holHd] using hst (by simp)
    have hne : tk ≠ t := by
      intro heq
      rw [heq] at hmem
      exact ht hmem
    refine ⟨l, cmlPEG.tokFalse, ?_⟩
    simpa [List.cons_append] using
      pegEval_tokeq_failure_ne (G := cmlPEG) t (tk := tk) (l := l)
        (rest := tl ++ sfx) hne

theorem peg_seql_tok_fail (t : Token) (rest : List CmlRule)
    (f : List CmlPT → List CmlPT) {i : List (Token × Locs)}
    {fl : Locs} {fe : List HolChar}
    (hf : PegEval cmlPEG (i, tokeq t) (.failure fl fe)) :
    PegEval cmlPEG (i, seqlCml (tokeq t :: rest) f) (.failure fl fe) :=
  peg_seql_cons_failure_of_head cmlPEG (tokeq t) rest f hf

theorem peg_seql_tok_fail_of_ne (t : Token) (rest : List CmlRule)
    (f : List CmlPT → List CmlPT) {tk : Token} {l : Locs}
    {i : List (Token × Locs)} (hne : tk ≠ t) :
    PegEval cmlPEG ((tk, l) :: i, seqlCml (tokeq t :: rest) f)
      (.failure l cmlPEG.tokFalse) :=
  peg_seql_cons_failure_of_head cmlPEG (tokeq t) rest f
    (pegEval_tokeq_failure_ne cmlPEG t hne)

theorem peg_choicel_cons_exists_success {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (a : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) {i0 i : List (α × Locs)}
    {r : List δ} {eo : Option (Locs × ε)}
    (ha : PegEval G (i0, a) (.success i r eo)) :
    ∃ eo', PegEval G (i0, choicelCml (a :: t)) (.success i r eo') :=
  ⟨eo, (peg_choicel_cons_success_iff G i0 a t i r eo).mpr (Or.inl ha)⟩

theorem peg_choicel_cons_exists_success_of_fail {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (a : PegSym α β (List δ) ε)
    (t : List (PegSym α β (List δ) ε)) {i0 i : List (α × Locs)}
    {r : List δ} {fl : Locs} {fe : ε}
    (hf : PegEval G (i0, a) (.failure fl fe))
    (ht : ∃ eo', PegEval G (i0, choicelCml t) (.success i r eo')) :
    ∃ eo'', PegEval G (i0, choicelCml (a :: t)) (.success i r eo'') := by
  obtain ⟨eo, ht⟩ := ht
  refine ⟨optmax maxErr (some (fl, fe)) eo, ?_⟩
  exact (peg_choicel_cons_success_iff G i0 a t i r _).mpr
    (Or.inr ⟨eo, fl, fe, hf, ht, rfl⟩)

theorem peg_choicel_prefix_success {α β δ ε : Type}
    (G : Peg α β (List δ) ε) (pre : List (PegSym α β (List δ) ε))
    (a : PegSym α β (List δ) ε) (suffix : List (PegSym α β (List δ) ε))
    {i0 i : List (α × Locs)} {r : List δ} {eo : Option (Locs × ε)}
    (hpre : ∀ b ∈ pre, ∃ fl fe, PegEval G (i0, b) (.failure fl fe))
    (ha : PegEval G (i0, a) (.success i r eo)) :
    ∃ eo', PegEval G (i0, choicelCml (pre ++ a :: suffix))
      (.success i r eo') := by
  induction pre with
  | nil => simpa using peg_choicel_cons_exists_success G a suffix ha
  | cons b rest ih =>
    obtain ⟨fl, fe, hf⟩ := hpre b (by simp)
    have hpre' : ∀ c ∈ rest, ∃ fl fe, PegEval G (i0, c) (.failure fl fe) :=
      fun c hc => hpre c (List.mem_cons_of_mem b hc)
    have ht := ih hpre'
    simpa [List.cons_append] using
      peg_choicel_cons_exists_success_of_fail G b (rest ++ a :: suffix) hf ht

theorem peg_det_success {α β γ ε : Type} (G : Peg α β γ ε) {i0 : List (α × Locs)}
    {e : PegSym α β γ ε} {i : List (α × Locs)} {r : γ} {eo : Option (Locs × ε)}
    {sr' : PegResult (List (α × Locs)) γ ε}
    (h : PegEval G (i0, e) (.success i r eo)) (h' : PegEval G (i0, e) sr') :
    sr' = .success i r eo :=
  ((peg_deterministic G).1 i0 e (.success i r eo) h sr').mp h'

theorem peg_det_failure {α β γ ε : Type} (G : Peg α β γ ε) {i0 : List (α × Locs)}
    {e : PegSym α β γ ε} {fl : Locs} {fe : ε}
    {sr' : PegResult (List (α × Locs)) γ ε}
    (h : PegEval G (i0, e) (.failure fl fe)) (h' : PegEval G (i0, e) sr') :
    sr' = .failure fl fe :=
  ((peg_deterministic G).1 i0 e (.failure fl fe) h sr').mp h'

theorem peg_failure_fields_eq {α β γ ε : Type} (G : Peg α β γ ε)
    {i0 : List (α × Locs)} {e : PegSym α β γ ε}
    {fl fl' : Locs} {fe fe' : ε}
    (h1 : PegEval G (i0, e) (.failure fl fe))
    (h2 : PegEval G (i0, e) (.failure fl' fe')) :
    fl' = fl ∧ fe' = fe := by
  have h := peg_det_failure G h1 h2
  simp only [PegResult.failure.injEq] at h
  exact h

macro "peg_unfold" " at " h:ident : tactic => `(tactic| (
  try simp only [peg_nt] at $h:ident
  simp [peg_step] at $h:ident))

macro "peg_unfold" : tactic => `(tactic| (
  try simp only [peg_nt]
  simp [peg_step]))

/-! ## Token and stop-set helpers -/

@[peg_step] theorem peg_optmax_some_none {β : Type} (f : β → β → β) (x : β) :
    optmax f (some x) none = some x := rfl

@[peg_step] theorem peg_maxErr_self {ε : Type} (x : Locs × ε) : maxErr x x = x := by
  unfold maxErr
  split
  · rfl
  · rfl

end Flapjack.CakeParser
