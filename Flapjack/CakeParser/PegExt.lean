module

public import Flapjack.CakeParser.PegSimp
public import Flapjack.CakeParser.PegFirstSets
public import Flapjack.CakeParser.PegCompleteMonotone

@[expose] public section

/-! Compositional extension predicates and closure lemmas for PEG symbol
evaluation under appending a fixed suffix.  These are Flapjack proof
infrastructure for the ordered-choice/sequence rules of PEG correctness
proofs; no separate HOL declaration. -/
namespace Flapjack.CakeParser

open Flapjack.Misc.Peg Flapjack.Misc.Grammar Flapjack.Misc.Location
open Flapjack.Basis.Pure.MlString

/-- A symbol succeeds on `i0 ++ sfx` whenever it succeeds on `i0`, provided
    its parsed tail satisfies `P`; result and error are preserved. -/
def PegSuccExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (P : List (α × Locs) → Prop)
    (s : PegSym α β γ ε) : Prop :=
  ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
    P i → PegEval G (i0, s) (.success i r eo) →
      PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo)

/-- A symbol keeps the same failure on `i0 ++ sfx` whenever it fails on `i0`. -/
def PegFailExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (s : PegSym α β γ ε) : Prop :=
  ∀ (fl : Locs) (fe : ε),
    PegEval G (i0, s) (.failure fl fe) →
      PegEval G (i0 ++ sfx, s) (.failure fl fe)

/-- Result-preserving success extension, with the error left existential. -/
def PegSuccResultExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (P : List (α × Locs) → Prop)
    (s : PegSym α β γ ε) : Prop :=
  ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
    P i → PegEval G (i0, s) (.success i r eo) →
      ∃ eo', PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo')

/-- Failure-existence extension, with fresh failure fields. -/
def PegFailResultExt {α β γ ε : Type} (G : Peg α β γ ε)
    (i0 sfx : List (α × Locs)) (s : PegSym α β γ ε) : Prop :=
  ∀ (fl : Locs) (fe : ε),
    PegEval G (i0, s) (.failure fl fe) →
      ∃ fl' fe', PegEval G (i0 ++ sfx, s) (.failure fl' fe')

theorem PegSuccExt.toResult {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β γ ε} (h : PegSuccExt G i0 sfx P s) :
    PegSuccResultExt G i0 sfx P s := by
  intro i r eo hP he
  exact ⟨eo, h i r eo hP he⟩

theorem PegFailExt.toResult {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β γ ε}
    (h : PegFailExt G i0 sfx s) : PegFailResultExt G i0 sfx s := by
  intro fl fe hf
  exact ⟨fl, fe, h fl fe hf⟩

theorem pegSuccExt_tok {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    (p : α → Bool) (f : α × Locs → γ) :
    PegSuccExt G i0 sfx P (.tok p f) := by
  intro i r eo _ h
  rw [peg_eval_tok_SOME] at h ⊢
  obtain ⟨tk, l, hP, hi0, hr, heo⟩ := h
  refine ⟨tk, l, hP, ?_, hr, heo⟩
  rw [hi0]
  rfl

theorem pegFailExt_tok {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)}
    (p : α → Bool) (f : α × Locs → γ) (hne : i0 ≠ []) :
    PegFailExt G i0 sfx (.tok p f) := by
  intro fl fe h
  rw [peg_eval_tok_NONE] at h ⊢
  rcases h with ⟨hd, rest, hi0, hfl, hfe, hP⟩ | ⟨hi0, hfl, hfe⟩
  · refine Or.inl ⟨hd, rest ++ sfx, ?_, hfl, hfe, hP⟩
    rw [hi0]
    rfl
  · exact absurd hi0 hne

theorem tokeq_success_append {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {t : Token} {i0 i : List (Token × Locs)}
    {r : List (Flapjack.Misc.Grammar.ParseTree Token β Locs)} {eo : Option (Locs × ε)}
    {sfx : List (Token × Locs)}
    (h : PegEval G (i0, tokeq t) (.success i r eo)) :
    ∃ l rest, i0 = (t, l) :: rest ∧ i = rest ∧ r = mktokLf (t, l) ∧
      eo = none ∧
      PegEval G (i0 ++ sfx, tokeq t) (.success (i ++ sfx) r none) := by
  rw [tokeq, peg_eval_tok_SOME] at h
  obtain ⟨h0, l, hP, hi0, hr, heo⟩ := h
  have hteq : h0 = t := of_decide_eq_true hP
  subst h0
  refine ⟨l, i, hi0, rfl, hr, heo, ?_⟩
  rw [hi0, tokeq, List.cons_append, hr]
  apply PegEval.tokSuccess
  simp

theorem tokeq_failure_cons_extend {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {t : Token} {tk : Token} {l : Locs} {rest : List (Token × Locs)}
    {fl : Locs} {fe : ε} {sfx : List (Token × Locs)}
    (h : PegEval G ((tk, l) :: rest, tokeq t) (.failure fl fe)) :
    PegEval G (((tk, l) :: rest) ++ sfx, tokeq t) (.failure fl fe) := by
  change PegEval G ((tk, l) :: rest,
    .tok (fun x : Token => decide (x = t)) (mktokLf (β := β) (loc := Locs)))
    (.failure fl fe) at h
  change PegEval G (((tk, l) :: rest) ++ sfx,
    .tok (fun x : Token => decide (x = t)) (mktokLf (β := β) (loc := Locs)))
    (.failure fl fe)
  exact pegFailExt_tok _ _ (by simp) fl fe h

theorem pegSuccExt_empty {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop} (c : γ) :
    PegSuccExt G i0 sfx P (.empty c) := by
  intro i r eo _ h
  rw [peg_eval_empty] at h ⊢
  simp only [PegResult.success.injEq] at h
  obtain ⟨hi, hr, heo⟩ := h
  subst i
  subst r
  subst eo
  rfl

theorem pegFailExt_try {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} (s : PegSym α β (List δ) ε) :
    PegFailExt G i0 sfx (tryCml s) := by
  intro fl fe h
  rw [peg_try_failure_iff] at h
  exact False.elim h

theorem pegSuccExt_pegf {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε} (hs : PegSuccExt G i0 sfx P s)
    (f : List δ → List δ) :
    PegSuccExt G i0 sfx P (pegfCml s f) := by
  intro i r eo hP h
  rw [peg_pegf_success_iff] at h ⊢
  obtain ⟨r0, eo0, h0, hr, heo⟩ := h
  exact ⟨r0, eo0, hs i r0 eo0 hP h0, hr, heo⟩

theorem pegFailExt_pegf {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β (List δ) ε}
    (hs : PegFailExt G i0 sfx s) (f : List δ → List δ) :
    PegFailExt G i0 sfx (pegfCml s f) := by
  intro fl fe h
  rw [peg_pegf_failure_iff] at h ⊢
  exact hs fl fe h

theorem pegSuccExt_choicel_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    (hhs : PegSuccExt G i0 sfx P h)
    (hhf : PegFailExt G i0 sfx h)
    (hts : PegSuccExt G i0 sfx P (choicelCml t)) :
    PegSuccExt G i0 sfx P (choicelCml (h :: t)) := by
  intro i r eo hP h
  rw [peg_choicel_cons_success_iff] at h ⊢
  rcases h with h1 | ⟨eo2, fl, fe, hf, ht, heq⟩
  · exact Or.inl (hhs i r eo hP h1)
  · exact Or.inr ⟨eo2, fl, fe, hhf fl fe hf, hts i r eo2 hP ht, heq⟩

theorem pegFailExt_choicel_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    (hhf : PegFailExt G i0 sfx h)
    (htf : PegFailExt G i0 sfx (choicelCml t)) :
    PegFailExt G i0 sfx (choicelCml (h :: t)) := by
  intro fl fe h
  rw [peg_choicel_cons_failure_iff] at h ⊢
  rcases h with ⟨fl1, fe1, fl2, fe2, h1, h2, heq⟩
  exact ⟨fl1, fe1, fl2, fe2, hhf fl1 fe1 h1, htf fl2 fe2 h2, heq⟩

theorem pegSuccExt_seql_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)}
    {P Q : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ}
    (hhs : PegSuccExt G i0 sfx Q h)
    (hQ : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) → Q i1)
    (hts : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) →
      PegSuccExt G i1 sfx P (seqlCml t id)) :
    PegSuccExt G i0 sfx P (seqlCml (h :: t) f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_cons_some] at h ⊢
  obtain ⟨i1, rh, rt, eo1, h1, h2, rfl⟩ := h
  have h1ext := hhs i1 rh eo1 (hQ i1 rh eo1 h1) h1
  have h2ext := (hts i1 rh eo1 h1) i rt eo hP h2
  exact ⟨i1 ++ sfx, rh, rt, eo1, h1ext, h2ext, rfl⟩

theorem pegFailExt_seql_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {Q : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ}
    (hhs : PegSuccExt G i0 sfx Q h)
    (hhf : PegFailExt G i0 sfx h)
    (hQ : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) → Q i1)
    (htf : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) → Q i1 →
      PegFailExt G i1 sfx (seqlCml t id)) :
    PegFailExt G i0 sfx (seqlCml (h :: t) f) := by
  intro fl fe h
  rw [peg_seql_cons_failure_iff] at h ⊢
  rcases h with h1 | ⟨i1, rh, eo1, h1, h2⟩
  · exact Or.inl (hhf fl fe h1)
  · have hQ1 := hQ i1 rh eo1 h1
    exact Or.inr ⟨i1 ++ sfx, rh, eo1, hhs i1 rh eo1 hQ1 h1,
      htf i1 rh eo1 h1 hQ1 fl fe h2⟩

theorem pegSuccExt_try {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε}
    (hs : PegSuccExt G i0 sfx P s) (hf : PegFailExt G i0 sfx s) :
    PegSuccExt G i0 sfx P (tryCml s) := by
  intro i r eo hP h
  rw [peg_try_success_iff] at h ⊢
  rcases h with ⟨fl, fe, hfail, hi, hr, heo⟩ |
    ⟨i1, r1, eo1, hsucc, hi, hr, heo⟩
  · refine Or.inl ⟨fl, fe, hf fl fe hfail, ?_, hr, heo⟩
    rw [hi]
  · have hP1 : P i1 := by simpa [hi] using hP
    refine Or.inr ⟨i1 ++ sfx, r1, eo1, hs i1 r1 eo1 hP1 hsucc, ?_, hr, heo⟩
    rw [hi]

theorem pegSuccResultExt_pegf {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε} (hs : PegSuccResultExt G i0 sfx P s)
    (f : List δ → List δ) :
    PegSuccResultExt G i0 sfx P (pegfCml s f) := by
  intro i r eo hP h
  rw [peg_pegf_success_iff] at h
  obtain ⟨r0, eo0, h0, rfl, rfl⟩ := h
  obtain ⟨eo', h0ext⟩ := hs i r0 eo0 hP h0
  exact ⟨none, (peg_pegf_success_iff G _ _ _ _ _ _).mpr ⟨r0, eo', h0ext, rfl, rfl⟩⟩

theorem pegSuccResultExt_choicel_cons {α β δ ε : Type}
    {G : Peg α β (List δ) ε} {i0 sfx : List (α × Locs)}
    {P : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    (hhs : PegSuccResultExt G i0 sfx P h)
    (hhf : PegFailResultExt G i0 sfx h)
    (hts : PegSuccResultExt G i0 sfx P (choicelCml t)) :
    PegSuccResultExt G i0 sfx P (choicelCml (h :: t)) := by
  intro i r eo hP h
  rw [peg_choicel_cons_success_iff] at h
  rcases h with h1 | ⟨eo2, fl, fe, hf, ht, _⟩
  · obtain ⟨eo', h1ext⟩ := hhs i r eo hP h1
    exact ⟨eo', (peg_choicel_cons_success_iff _ _ _ _ _ _ _).mpr (Or.inl h1ext)⟩
  · obtain ⟨fl', fe', hfext⟩ := hhf fl fe hf
    obtain ⟨eo', htext⟩ := hts i r eo2 hP ht
    refine ⟨optmax maxErr (some (fl', fe')) eo', ?_⟩
    exact (peg_choicel_cons_success_iff _ _ _ _ _ _ _).mpr
      (Or.inr ⟨eo', fl', fe', hfext, htext, rfl⟩)

theorem pegSuccResultExt_seql_cons {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P Q : List (α × Locs) → Prop}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ}
    (hhs : PegSuccResultExt G i0 sfx Q h)
    (hQ : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) → Q i1)
    (hts : ∀ i1 r1 eo1, PegEval G (i0, h) (.success i1 r1 eo1) →
      PegSuccResultExt G i1 sfx P (seqlCml t id)) :
    PegSuccResultExt G i0 sfx P (seqlCml (h :: t) f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, h1, h2, rfl⟩ := h
  obtain ⟨eo1', h1ext⟩ := hhs i1 rh eo1 (hQ i1 rh eo1 h1) h1
  obtain ⟨eo2', h2ext⟩ := (hts i1 rh eo1 h1) i rt eo hP h2
  refine ⟨eo2', ?_⟩
  exact (pegEval_seqlCml_cons_some _ _ _ _ _ _ _ _).mpr
    ⟨i1 ++ sfx, rh, rt, eo1', h1ext, h2ext, rfl⟩

theorem pegSuccResultExt_try {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε}
    (hs : PegSuccResultExt G i0 sfx P s)
    (hf : PegFailResultExt G i0 sfx s) :
    PegSuccResultExt G i0 sfx P (tryCml s) := by
  intro i r eo hP h
  rw [peg_try_success_iff] at h
  rcases h with ⟨fl, fe, hfail, hi, hr, heo⟩ |
    ⟨i1, r1, eo1, hsucc, hi, hr, heo⟩
  · obtain ⟨fl', fe', hfailExt⟩ := hf fl fe hfail
    refine ⟨optmax maxErr (some (fl', fe')) none, ?_⟩
    refine (peg_try_success_iff _ _ _ _ _ _).mpr
      (Or.inl ⟨fl', fe', hfailExt, ?_, hr, rfl⟩)
    rw [hi]
  · have hP1 : P i1 := by simpa [hi] using hP
    obtain ⟨eo', hsuccExt⟩ := hs i1 r1 eo1 hP1 hsucc
    refine ⟨eo', ?_⟩
    refine (peg_try_success_iff _ _ _ _ _ _).mpr
      (Or.inr ⟨i1 ++ sfx, r1, eo', hsuccExt, ?_, hr, rfl⟩)
    rw [hi]

theorem pegSuccExt_of_pointwise {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β γ ε}
    (h : ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
      PegEval G (i0, s) (.success i r eo) →
        PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo)) :
    PegSuccExt G i0 sfx (fun _ => True) s := by
  intro i r eo _ hpe
  exact h i r eo hpe

theorem pegSuccResultExt_of_pointwise {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β γ ε}
    (h : ∀ (i : List (α × Locs)) (r : γ) (eo : Option (Locs × ε)),
      PegEval G (i0, s) (.success i r eo) →
        PegEval G (i0 ++ sfx, s) (.success (i ++ sfx) r eo)) :
    PegSuccResultExt G i0 sfx (fun _ => True) s := by
  intro i r eo _ hpe
  exact ⟨eo, h i r eo hpe⟩

theorem pegFailExt_of_success {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β γ ε}
    {i : List (α × Locs)} {r : γ} {eo : Option (Locs × ε)}
    (hs : PegEval G (i0, s) (.success i r eo)) :
    PegFailExt G i0 sfx s := by
  intro fl fe hf
  have hdet := peg_det_success G hs hf
  simp at hdet

theorem pegFailResultExt_of_success {α β γ ε : Type} {G : Peg α β γ ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β γ ε}
    {i : List (α × Locs)} {r : γ} {eo : Option (Locs × ε)}
    (hs : PegEval G (i0, s) (.success i r eo)) :
    PegFailResultExt G i0 sfx s := by
  intro fl fe hf
  have hdet := peg_det_success G hs hf
  simp at hdet

theorem pegSuccExt_seql_single {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε} {f : List δ → List δ}
    (hs : PegSuccExt G i0 sfx P s) :
    PegSuccExt G i0 sfx P (seqlCml [s] f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_single] at h ⊢
  obtain ⟨i1, rh, eo1, h1, hi, hr, heo⟩ := h
  subst i
  subst r
  subst eo
  refine ⟨i1 ++ sfx, rh, eo1, ?_, rfl, rfl, rfl⟩
  exact hs i1 rh eo1 hP h1

theorem pegSuccResultExt_seql_single {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {P : List (α × Locs) → Prop}
    {s : PegSym α β (List δ) ε} {f : List δ → List δ}
    (hs : PegSuccResultExt G i0 sfx P s) :
    PegSuccResultExt G i0 sfx P (seqlCml [s] f) := by
  intro i r eo hP h
  rw [pegEval_seqlCml_single] at h
  obtain ⟨i1, rh, eo1, h1, hi, hr, heo⟩ := h
  subst i
  subst r
  subst eo
  obtain ⟨eo', h1'⟩ := hs i1 rh eo1 hP h1
  refine ⟨none, ?_⟩
  rw [pegEval_seqlCml_single]
  exact ⟨i1 ++ sfx, rh, eo', h1', rfl, rfl, rfl⟩

theorem pegFailExt_seql_single {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β (List δ) ε}
    {f : List δ → List δ} (hs : PegFailExt G i0 sfx s) :
    PegFailExt G i0 sfx (seqlCml [s] f) := by
  intro fl fe h
  rw [peg_seql_single_failure_iff] at h ⊢
  exact hs fl fe h

theorem pegFailResultExt_seql_single {α β δ ε : Type} {G : Peg α β (List δ) ε}
    {i0 sfx : List (α × Locs)} {s : PegSym α β (List δ) ε}
    {f : List δ → List δ} (hs : PegFailResultExt G i0 sfx s) :
    PegFailResultExt G i0 sfx (seqlCml [s] f) := by
  intro fl fe h
  rw [peg_seql_single_failure_iff] at h
  obtain ⟨fl', fe', h'⟩ := hs fl fe h
  refine ⟨fl', fe', ?_⟩
  rw [peg_seql_single_failure_iff]
  exact h'

theorem pegFailResultExt_choicel_cons {α β δ ε : Type}
    {G : Peg α β (List δ) ε} {i0 sfx : List (α × Locs)}
    {h : PegSym α β (List δ) ε} {t : List (PegSym α β (List δ) ε)}
    (hhf : PegFailResultExt G i0 sfx h)
    (htf : PegFailResultExt G i0 sfx (choicelCml t)) :
    PegFailResultExt G i0 sfx (choicelCml (h :: t)) := by
  intro fl fe h
  rw [peg_choicel_cons_failure_iff] at h
  obtain ⟨fl1, fe1, fl2, fe2, h1, h2, _⟩ := h
  obtain ⟨fl1', fe1', h1'⟩ := hhf fl1 fe1 h1
  obtain ⟨fl2', fe2', h2'⟩ := htf fl2 fe2 h2
  refine ⟨(maxErr (fl1', fe1') (fl2', fe2')).1,
    (maxErr (fl1', fe1') (fl2', fe2')).2, ?_⟩
  rw [peg_choicel_cons_failure_iff]
  exact ⟨fl1', fe1', fl2', fe2', h1', h2', rfl⟩

theorem pegSuccResultExt_tokeq {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {i0 sfx : List (Token × Locs)} {P : List (Token × Locs) → Prop}
    {t : Token} :
    PegSuccResultExt G i0 sfx P (tokeq t) := by
  intro i r eo _ h
  rw [pegEval_tokeq_success] at h
  obtain ⟨l, rest, hi0, hi, hr, heo⟩ := h
  subst i0
  subst i
  subst r
  subst eo
  refine ⟨none, ?_⟩
  rw [pegEval_tokeq_success]
  exact ⟨l, rest ++ sfx, by simp, rfl, rfl, rfl⟩

theorem pegFailExt_seql_tok_of_false {α β δ ε : Type}
    {G : Peg α β (List δ) ε} {tk : α} {l : Locs}
    {rest sfx : List (α × Locs)} {p : α → Bool} {g : α × Locs → List δ}
    {tail : List (PegSym α β (List δ) ε)} {f : List δ → List δ}
    (hP : p tk = false) :
    PegFailExt G ((tk, l) :: rest) sfx (seqlCml (.tok p g :: tail) f) := by
  intro fl fe h
  rw [peg_seql_cons_failure_iff] at h ⊢
  rcases h with h1 | ⟨i1, rh, eo1, h1, _⟩
  · exact Or.inl (pegFailExt_tok p g (by simp) fl fe h1)
  · rw [peg_eval_tok_SOME] at h1
    obtain ⟨tk', l', hP', hi0, _, _⟩ := h1
    obtain ⟨hp, _⟩ := (List.cons.injEq _ _ _ _).mp hi0
    obtain ⟨htk, _⟩ := (Prod.mk.injEq _ _ _ _).mp hp
    rw [← htk] at hP'
    rw [hP] at hP'
    simp at hP'

theorem pegFailResultExt_pnt_of_notin {N : Nonterminal} {tk : Token}
    {l : Locs} {rest sfx : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT N)])
    (hnot0 : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmem : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    PegFailResultExt cmlPEG ((tk, l) :: rest) sfx (pnt N) := by
  intro _fl _fe _
  obtain ⟨fl', fe', hf'⟩ := peg_respects_firstSets (mkNT N) (rest ++ sfx) tk l
    ⟨hnot, hnot0, hmem⟩
  refine ⟨fl', fe', ?_⟩
  simpa [List.cons_append, pnt] using hf'

/-- Side condition for extending a nonterminal success: the result tail and
    the suffix both start with tokens in the nonterminal's stopper set. -/
def StopCondition (N : Nonterminal) (sfx : List (Token × Locs))
    (i : List (Token × Locs)) : Prop :=
  (i ≠ [] → (holHd i).1 ∈ stoppers N) ∧
    (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)

theorem pegRespectsFirstSetsFailure {N : Nonterminal}
    {tk : Token} {l : Locs} {rest sfx : List (Token × Locs)}
    (hnot : tk ∉ firstSet cmlG [Symbol.nt (mkNT N)])
    (hnotPeg : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmemG : (.nt (mkNT N) id) ∈ Gexprs cmlPEG) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: (rest ++ sfx), pnt N)
      (.failure fl fe) := by
  obtain ⟨fl, fe, hf⟩ := peg_respects_firstSets (mkNT N) (rest ++ sfx) tk l
    ⟨hnot, hnotPeg, hmemG⟩
  exact ⟨fl, fe, by simpa [pnt] using hf⟩

theorem try_pnt_tokeq_succ_result {N : Nonterminal} {t : Token}
    (base i1 sfx : List (Token × Locs))
    (hnotPeg : ¬ Peg0 cmlPEG (.nt (mkNT N) id))
    (hmemG : (.nt (mkNT N) id) ∈ Gexprs cmlPEG)
    (hnotin : t ∉ firstSet cmlG [Symbol.nt (mkNT N)])
    (htmem : t ∈ stoppers N)
    (hmono : ∀ (j : List (Token × Locs)), j.length < base.length →
      ∀ (i : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        StopCondition N sfx i →
        PegEval cmlPEG (j, pnt N) (.success i r eo) →
        PegEval cmlPEG (j ++ sfx, pnt N) (.success (i ++ sfx) r eo))
    (hi1_lt : i1.length < base.length)
    (i : List (Token × Locs)) (rt : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i1, seqlCml [tryCml (pnt N), tokeq t] id)
      (.success i rt eo)) :
    ∃ eo', PegEval cmlPEG (i1 ++ sfx,
      seqlCml [tryCml (pnt N), tokeq t] id) (.success (i ++ sfx) rt eo') := by
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨iTry, rtry, rtTail, eoTry, htry, hrbTail, hr⟩ := h
  rw [pegEval_seqlCml_single] at hrbTail
  obtain ⟨i2, rr, eo2, hrb, hi2, hrtTail, heoTail⟩ := hrbTail
  rw [pegEval_tokeq_success] at hrb
  obtain ⟨l1, rest1, hirb, hirb_tail, hrr, heo_rb⟩ := hrb
  have hi_rest1 : i = rest1 := by rw [hi2, hirb_tail]
  rw [peg_try_success_iff] at htry
  rcases htry with ⟨fl, fe, hfail, hiTry_eq, hrtry, _⟩ |
    ⟨iP, rP, eoP, hpat, hiTry_eq, hrtry, _⟩
  · have hi1_rb : i1 = (t, l1) :: rest1 := by
      rw [← hiTry_eq]
      exact hirb
    obtain ⟨fl', fe', hfailExt⟩ :=
      pegRespectsFirstSetsFailure (N := N) (tk := t) (l := l1)
        (rest := rest1) (sfx := sfx) hnotin hnotPeg hmemG
    have hfailExt' : PegEval cmlPEG (i1 ++ sfx, pnt N) (.failure fl' fe') := by
      rw [hi1_rb]
      exact hfailExt
    have htryExt : PegEval cmlPEG (i1 ++ sfx, tryCml (pnt N))
        (.success (i1 ++ sfx) [] (some (fl', fe'))) :=
      peg_try_success_of_fail cmlPEG (pnt N) hfailExt'
    have hrbExt : PegEval cmlPEG (i1 ++ sfx, tokeq t)
        (.success (i ++ sfx) rr none) := by
      rw [hi1_rb, hi_rest1]
      simpa [hrr] using pegEval_tokeq_self cmlPEG t l1 (rest1 ++ sfx)
    have htailExt : PegEval cmlPEG (i1 ++ sfx,
        seqlCml [tokeq t] id) (.success (i ++ sfx) rr none) := by
      have hs := peg_seql_single_success cmlPEG (tokeq t) id hrbExt
      simpa using hs
    refine ⟨none, ?_⟩
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i1 ++ sfx, [], rr, some (fl', fe'), htryExt, htailExt, ?_⟩
    rw [hr, hrtTail, hrtry]
    simp
  · have hiP_rb : iP = (t, l1) :: rest1 := by
      rw [← hiTry_eq]
      exact hirb
    have hPstop : StopCondition N sfx iP := by
      constructor
      · intro _
        rw [hiP_rb]
        simpa [holHd] using htmem
      · intro hh
        rw [hiP_rb] at hh
        exact absurd hh.1 (by simp)
    have hpatExt := hmono i1 hi1_lt iP rP eoP hPstop hpat
    have htryExt : PegEval cmlPEG (i1 ++ sfx, tryCml (pnt N))
        (.success (iP ++ sfx) rP eoP) :=
      peg_try_success_of_success cmlPEG (pnt N) hpatExt
    have hrbExt : PegEval cmlPEG (iP ++ sfx, tokeq t)
        (.success (i ++ sfx) rr none) := by
      rw [hiP_rb, hi_rest1]
      simpa [hrr] using pegEval_tokeq_self cmlPEG t l1 (rest1 ++ sfx)
    have htailExt : PegEval cmlPEG (iP ++ sfx,
        seqlCml [tokeq t] id) (.success (i ++ sfx) rr none) := by
      have hs := peg_seql_single_success cmlPEG (tokeq t) id hrbExt
      simpa using hs
    refine ⟨none, ?_⟩
    rw [pegEval_seqlCml_cons_some]
    refine ⟨iP ++ sfx, rP, rr, eoP, htryExt, htailExt, ?_⟩
    rw [hr, hrtTail, hrtry]
    simp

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
    (t := [tokeq .asT]) (f := id) hhead (by intro _ _ _ _; trivial) htail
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
  have hiFsfx : iF ++ sfx = sfx := by rw [hiF]; simp
  have htok'' : PegEval cmlPEG (iF ++ sfx, tokeq .asT) (.failure fl' fe') := by
    rw [hiFsfx]
    exact htok'
  refine ⟨fl', fe', ?_⟩
  exact peg_seql_cons_failure_of_tail cmlPEG (pnt .nV) [tokeq .asT] id
    hnvExt (peg_seql_single_failure cmlPEG (tokeq .asT) id htok'')

theorem pegSuccExt_tokeq {β ε : Type}
    (G : Peg Token β (List (Flapjack.Misc.Grammar.ParseTree Token β Locs)) ε)
    {i0 sfx : List (Token × Locs)} {P : List (Token × Locs) → Prop}
    {t : Token} :
    PegSuccExt G i0 sfx P (tokeq t) := by
  intro i r eo _ h
  rw [pegEval_tokeq_success] at h
  obtain ⟨l, rest, hi0, hi, hr, heo⟩ := h
  subst i0
  subst i
  subst r
  subst eo
  rw [pegEval_tokeq_success]
  exact ⟨l, rest ++ sfx, by simp, rfl, rfl, rfl⟩

theorem tokeq_seql_two_succ_result {t1 t2 : Token}
    {f : List CmlPT → List CmlPT}
    (i0 sfx i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, seqlCml [tokeq t1, tokeq t2] f)
      (.success i r eo)) :
    ∃ eo', PegEval cmlPEG (i0 ++ sfx,
      seqlCml [tokeq t1, tokeq t2] f) (.success (i ++ sfx) r eo') := by
  have hhead : PegSuccResultExt cmlPEG i0 sfx (fun _ => True) (tokeq t1) :=
    pegSuccResultExt_tokeq (G := cmlPEG) (i0 := i0) (sfx := sfx)
      (P := fun _ => True) (t := t1)
  have htail : ∀ i1 r1 eo1, PegEval cmlPEG (i0, tokeq t1) (.success i1 r1 eo1) →
      PegSuccResultExt cmlPEG i1 sfx (fun _ => True)
        (seqlCml [tokeq t2] id) := by
    intro i1 _ _ _
    exact pegSuccResultExt_seql_single (P := fun _ => True)
      (pegSuccResultExt_tokeq (G := cmlPEG) (i0 := i1) (sfx := sfx)
        (P := fun _ => True) (t := t2))
  have hres := pegSuccResultExt_seql_cons (G := cmlPEG) (i0 := i0) (sfx := sfx)
    (P := fun _ => True) (Q := fun _ => True) (h := tokeq t1)
    (t := [tokeq t2]) (f := f) hhead (by intro _ _ _ _; trivial) htail
  exact hres i r eo trivial h

theorem tokeq_pnt_tokeq_seql_succ_result {N : Nonterminal} {t1 t2 : Token}
    {f : List CmlPT → List CmlPT}
    (i0 sfx i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (htmem : t2 ∈ stoppers N)
    (hmono : ∀ (j : List (Token × Locs)), j.length < i0.length →
      ∀ (i : List (Token × Locs)) (r : List CmlPT)
        (eo : Option (Locs × List HolChar)),
        StopCondition N sfx i →
        PegEval cmlPEG (j, pnt N) (.success i r eo) →
        PegEval cmlPEG (j ++ sfx, pnt N) (.success (i ++ sfx) r eo))
    (h : PegEval cmlPEG (i0, seqlCml [tokeq t1, pnt N, tokeq t2] f)
      (.success i r eo)) :
    ∃ eo', PegEval cmlPEG (i0 ++ sfx,
      seqlCml [tokeq t1, pnt N, tokeq t2] f) (.success (i ++ sfx) r eo') := by
  rw [pegEval_seqlCml_cons_some] at h
  obtain ⟨i1, rh, rt, eo1, h1, hrest, hr⟩ := h
  rw [pegEval_seqlCml_cons_some] at hrest
  obtain ⟨i2, rp, rt2, eo4, hpat, hrest2, hrt⟩ := hrest
  rw [pegEval_seqlCml_single] at hrest2
  obtain ⟨i3, rr, eo5, hrpar, hi3, hrt2, _⟩ := hrest2
  have h1Orig := h1
  rw [pegEval_tokeq_success] at h1Orig
  obtain ⟨l1, rest1, hi0eq, hi1eq, _, _⟩ := h1Orig
  have hi1_lt : i1.length < i0.length := by
    rw [hi0eq, hi1eq]
    simp
  have h1ext : PegEval cmlPEG (i0 ++ sfx, tokeq t1)
      (.success (i1 ++ sfx) rh eo1) :=
    (pegSuccExt_tokeq (G := cmlPEG) (P := fun _ => True)
      (i0 := i0) (sfx := sfx) (t := t1)) i1 rh eo1 trivial h1
  have hrparOrig := hrpar
  rw [pegEval_tokeq_success] at hrparOrig
  obtain ⟨l2, rest2, hi2eq, _, _, _⟩ := hrparOrig
  have hPstop : StopCondition N sfx i2 := by
    constructor
    · intro _
      rw [hi2eq]
      simpa [holHd] using htmem
    · intro hh
      rw [hi2eq] at hh
      exact absurd hh.1 (by simp)
  have hpatExt := hmono i1 hi1_lt i2 rp eo4 hPstop hpat
  have hrparExt : PegEval cmlPEG (i2 ++ sfx, tokeq t2)
      (.success (i3 ++ sfx) rr eo5) :=
    (pegSuccExt_tokeq (G := cmlPEG) (P := fun _ => True)
      (i0 := i2) (sfx := sfx) (t := t2)) i3 rr eo5 trivial hrpar
  have hrparExt' : PegEval cmlPEG (i2 ++ sfx, tokeq t2)
      (.success (i ++ sfx) rr eo5) := by
    rw [hi3]
    exact hrparExt
  have htailExt : PegEval cmlPEG (i2 ++ sfx, seqlCml [tokeq t2] id)
      (.success (i ++ sfx) rr none) := by
    have hs := peg_seql_single_success cmlPEG (tokeq t2) id hrparExt'
    simpa using hs
  have hrestExt : PegEval cmlPEG (i1 ++ sfx,
      seqlCml [pnt N, tokeq t2] id) (.success (i ++ sfx) rt none) := by
    rw [pegEval_seqlCml_cons_some]
    refine ⟨i2 ++ sfx, rp, rr, eo4, hpatExt, htailExt, ?_⟩
    simp [hrt, hrt2]
  refine ⟨none, ?_⟩
  rw [pegEval_seqlCml_cons_some]
  refine ⟨i1 ++ sfx, rh, rt, eo1, h1ext, hrestExt, ?_⟩
  exact hr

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

theorem pegEval_seqlCml_success_error_none {α β δ ε : Type}
    {G : Peg α β (List δ) ε} {l : List (PegSym α β (List δ) ε)}
    {f : List δ → List δ} {i0 i : List (α × Locs)} {r : List δ}
    {eo : Option (Locs × ε)}
    (h : PegEval G (i0, seqlCml l f) (.success i r eo)) : eo = none := by
  induction l generalizing i0 i r f with
  | nil =>
    rw [pegEval_seqlCml_nil] at h
    exact h.2.2
  | cons s t ih =>
    rw [pegEval_seqlCml_cons_some] at h
    obtain ⟨i1, rh, rt, eo1, _, htail, _⟩ := h
    exact ih htail

theorem tokeq_seql_two_succ {t1 t2 : Token}
    {f : List CmlPT → List CmlPT}
    (i0 sfx i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (h : PegEval cmlPEG (i0, seqlCml [tokeq t1, tokeq t2] f)
      (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx,
      seqlCml [tokeq t1, tokeq t2] f) (.success (i ++ sfx) r eo) := by
  have hhead : PegSuccExt cmlPEG i0 sfx (fun _ => True) (tokeq t1) :=
    pegSuccExt_tokeq (G := cmlPEG) (i0 := i0) (sfx := sfx)
      (P := fun _ => True) (t := t1)
  have htail : ∀ i1 r1 eo1, PegEval cmlPEG (i0, tokeq t1) (.success i1 r1 eo1) →
      PegSuccExt cmlPEG i1 sfx (fun _ => True)
        (seqlCml [tokeq t2] id) := by
    intro i1 _ _ _
    exact pegSuccExt_seql_single (P := fun _ => True)
      (pegSuccExt_tokeq (G := cmlPEG) (i0 := i1) (sfx := sfx)
        (P := fun _ => True) (t := t2))
  have hres := pegSuccExt_seql_cons (G := cmlPEG) (i0 := i0) (sfx := sfx)
    (P := fun _ => True) (Q := fun _ => True) (h := tokeq t1)
    (t := [tokeq t2]) (f := f) hhead (by intro _ _ _ _; trivial) htail
  exact hres i r eo trivial h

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

theorem tok_fail_pred {p : Token → Bool} {tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hP : p tk = false) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, .tok p mktokLf)
      (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, peg_tok_failure_of_false cmlPEG (f := mktokLf) hP⟩

theorem tokeq_fail_ne {t tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, tokeq t) (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, pegEval_tokeq_failure_ne (G := cmlPEG) t hne⟩

theorem seql_tok_fail_ne {t tk : Token} {l : Locs}
    {rest : List (Token × Locs)} (tail : List CmlRule)
    (f : List CmlPT → List CmlPT) (hne : tk ≠ t) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, seqlCml (tokeq t :: tail) f)
      (.failure fl fe) :=
  ⟨l, cmlPEG.tokFalse, peg_seql_tok_fail_of_ne t tail f hne⟩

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

theorem tok_list_success_append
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
    exact hstxNotIn ⟨by rw [hi2]; exact hh.1, hh.2⟩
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

theorem trySep_succ {Head Tail N : Nonterminal} {sep : Token}
    (hsub : stoppers N ⊆ stoppers Head)
    (hsubTail : stoppers N ⊆ stoppers Tail)
    (hsepHead : sep ∈ stoppers Head) (hsepNot : sep ∉ stoppers N)
    (hnotHead : ¬ Peg0 cmlPEG (.nt (mkNT Head) id))
    (hlook : cmlPEG.rules.lookup (mkNT N) =
      some (seqlCml [pnt Head, tryCml (seqlCml [tokeq sep, pnt Tail] id)]
        (bindNT N)))
    (i0 sfx : List (Token × Locs)) (i : List (Token × Locs)) (r : List CmlPT)
    (eo : Option (Locs × List HolChar))
    (hst : i ≠ [] → (holHd i).1 ∈ stoppers N)
    (hstx : i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers N)
    (hHead : PegSuccExt cmlPEG i0 sfx (StopCondition Head sfx) (pnt Head))
    (tailMono : ∀ (i2 i : List (Token × Locs)) (r : List CmlPT)
      (eo : Option (Locs × List HolChar)) (sfx : List (Token × Locs)),
      i2.length < i0.length →
      (i ≠ [] → (holHd i).1 ∈ stoppers Tail) →
      (i = [] ∧ sfx ≠ [] → (holHd sfx).1 ∈ stoppers Tail) →
      PegEval cmlPEG (i2, pnt Tail) (.success i r eo) →
      PegEval cmlPEG (i2 ++ sfx, pnt Tail) (.success (i ++ sfx) r eo))
    (h : PegEval cmlPEG (i0, .nt (mkNT N) id) (.success i r eo)) :
    PegEval cmlPEG (i0 ++ sfx, .nt (mkNT N) id)
      (.success (i ++ sfx) r eo) := by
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
    have hstHead : StopCondition Head sfx i1 :=
      ⟨fun hne => hsub (hst1 hne), fun hh => hsub (hstx1 hh)⟩
    have h1ext := hHead i1 rh eo1 hstHead h1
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
    have hstHead : StopCondition Head sfx ((sep, l) :: i2) := by
      constructor
      · intro _
        simpa [holHd] using hsepHead
      · intro hh
        cases hh.1
    have h1ext := hHead ((sep, l) :: i2) rh eo1 hstHead h1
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

theorem patternList_fail_of_notin {tk : Token} {l : Locs}
    {rest : List (Token × Locs)}
    (h : tk ∉ firstSet cmlG [Symbol.nt (mkNT .nPatternList)]) :
    ∃ fl fe, PegEval cmlPEG ((tk, l) :: rest, pnt .nPatternList) (.failure fl fe) := by
  simpa [pnt] using peg_respects_firstSets (mkNT .nPatternList) rest tk l
    ⟨h, notPeg0_nPatternList, mem_Gexprs_nPatternList⟩

theorem mem_stoppers_nPbase {tk : Token} : tk ∈ stoppers .nPbase := by
  simp [stoppers]

theorem mem_stoppers_nPtuple {tk : Token} : tk ∈ stoppers .nPtuple := by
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
    exact hstxCons ⟨by rw [hi2]; exact hh.1, hh.2⟩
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
            have hmem := hstx ⟨hi_empty, by rw [hsfx]; simp⟩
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
